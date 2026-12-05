module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rhitankar Bandyopadhyay and Malay Ghosh,
"Asymptotic Minimax Estimation under Global--Local Priors", arXiv:2607.29498 (v1),
https://arxiv.org/abs/2607.29498. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import TauCeti.Probability.Distributions.BetaPrime.Basic

/-!
# Global--Local Shrinkage Priors and Slowly Varying Benchmarks

This module formalizes the slowly varying local-scale prior density, regularity typeclass,
numerator/denominator integral bounds, and TPBN/horseshoe benchmark instantiations shared across
the exponential-prior and inverse-gamma-prior analyses of `arXiv:2607.29498v1` ("Asymptotic Minimax
Estimation under Global--Local Priors" by Rhitankar Bandyopadhyay and Malay Ghosh).

## Main declarations

- **Slowly varying local scale priors**:
  `localScalePDFReal`, `localScaleMeasure`, `IsGlobalLocalScalePrior`,
  `IsGlobalLocalScalePrior.setIntegral_one_add_mul_sq_ge`,
  `IsGlobalLocalScalePrior.setIntegral_mul_one_add_mul_sq_le`.
- **TPBN and horseshoe benchmarks**:
  `tpbnSlowlyVarying`, `tpbnNormConst`, `localScalePDFReal_tpbn_eq_betaPrimePDFReal`,
  `localScaleMeasure_tpbn_eq_betaPrimeMeasure`, `isGlobalLocalScalePrior_tpbn`,
  `horseshoeSlowlyVarying`, `isGlobalLocalScalePrior_horseshoe`.
- **Shrinkage factor**:
  `shrinkageKappa`, `lt_shrinkageKappa_iff`.

## Source correspondence

Read against `main.tex` (`arXiv:2607.29498v1`):

- Section 2 (iii) & Section 3 (iii) (local scale priors and TPBN/horseshoe benchmarks, Eq. (1)):
  `localScalePDFReal`, `localScaleMeasure`, `IsGlobalLocalScalePrior`, `tpbnSlowlyVarying`,
  `tpbnNormConst`, `horseshoeSlowlyVarying`, `isGlobalLocalScalePrior_tpbn`,
  `isGlobalLocalScalePrior_horseshoe`.
- Section 4 & Section 5: `IsGlobalLocalScalePrior.setIntegral_one_add_mul_sq_ge`,
  `IsGlobalLocalScalePrior.setIntegral_mul_one_add_mul_sq_le`.
- Section 2 Eq. (2): `shrinkageKappa`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_29498

/-! ### 1. Slowly Varying Local Scale Priors -/

section LocalScalePriors

/-- Real-valued probability density of the local scale variance parameter $\lambda^2 > 0$ under
a slowly varying global--local prior with tail exponent $a > 0$, normalizing constant $K > 0$, and
slowly varying factor $L$: $v \mapsto K v^{-a - 1} L(v)$ for $v > 0$ and $0$ otherwise. -/
def localScalePDFReal (a K : ℝ) (L : ℝ → ℝ) (v : ℝ) : ℝ :=
  if 0 < v then K * v ^ (-a - 1) * L v else 0

/-- Definitional unfolding of `localScalePDFReal`. -/
lemma localScalePDFReal_def (a K : ℝ) (L : ℝ → ℝ) :
    localScalePDFReal a K L = fun v ↦ if 0 < v then K * v ^ (-a - 1) * L v else 0 := rfl

/-- Evaluation of `localScalePDFReal` at a positive variance `v > 0`. -/
@[simp, grind =]
lemma localScalePDFReal_of_pos (a K : ℝ) (L : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    localScalePDFReal a K L v = K * v ^ (-a - 1) * L v := by
  simp [localScalePDFReal_def, hv]

/-- Evaluation of `localScalePDFReal` at a nonpositive variance `v ≤ 0`. -/
@[simp, grind =]
lemma localScalePDFReal_of_nonpos (a K : ℝ) (L : ℝ → ℝ) {v : ℝ} (hv : v ≤ 0) :
    localScalePDFReal a K L v = 0 := by
  simp [localScalePDFReal_def, hv]

/-- Nonnegativity of `localScalePDFReal` when `0 ≤ K` and `L ≥ 0` on `(0, ∞)`. -/
lemma localScalePDFReal_nonneg {a K : ℝ} (hK : 0 ≤ K) {L : ℝ → ℝ}
    (hL : ∀ u > 0, 0 ≤ L u) (v : ℝ) : 0 ≤ localScalePDFReal a K L v := by
  by_cases hv : 0 < v
  · rw [localScalePDFReal_of_pos a K L hv]
    exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hv.le _)) (hL v hv)
  · rw [localScalePDFReal_of_nonpos a K L (not_lt.mp hv)]

/-- Measurability of `fun v ↦ if 0 < v then L v else 0` from monotonicity and nonnegativity on
`(0, ∞)` alone, without any separate measurability assumption on `L`. -/
private lemma measurable_posTrunc_of_monotoneOn {L : ℝ → ℝ}
    (hmono : MonotoneOn L (Ioi 0)) (hpos : ∀ u > 0, 0 ≤ L u) :
    Measurable (fun v : ℝ ↦ if 0 < v then L v else 0) := by
  refine Monotone.measurable fun x y hxy ↦ ?_
  by_cases hx : 0 < x
  · have hy : 0 < y := hx.trans_le hxy
    simp only [hx, hy, ↓reduceIte]
    exact hmono hx hy hxy
  · simp only [hx, ↓reduceIte]
    split_ifs with hy
    · exact hpos y hy
    · exact le_rfl

/-- Measurability of `localScalePDFReal` when `L` is monotone and nonnegative on `(0, ∞)`. -/
lemma measurable_localScalePDFReal (a K : ℝ) {L : ℝ → ℝ}
    (hmono : MonotoneOn L (Ioi 0)) (hpos : ∀ u > 0, 0 ≤ L u) :
    Measurable (localScalePDFReal a K L) := by
  have htrunc : Measurable (fun v : ℝ ↦ if 0 < v then L v else 0) :=
    measurable_posTrunc_of_monotoneOn hmono hpos
  have heq : localScalePDFReal a K L =
      fun v ↦ (K * v ^ (-a - 1)) * (if 0 < v then L v else 0) := by
    ext v
    by_cases hv : 0 < v
    · simp [localScalePDFReal_of_pos, hv]
    · simp [localScalePDFReal_of_nonpos, not_lt.mp hv, hv]
  rw [heq]
  exact (measurable_const.mul (measurable_id.pow_const (-a - 1))).mul htrunc

/-- Measure on `ℝ` for the local scale variance $\lambda^2$ induced by the density
`localScalePDFReal a K L` with respect to Lebesgue measure. -/
def localScaleMeasure (a K : ℝ) (L : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun v ↦ ENNReal.ofReal (localScalePDFReal a K L v))

/-- Definitional unfolding of `localScaleMeasure`. -/
lemma localScaleMeasure_def (a K : ℝ) (L : ℝ → ℝ) :
    localScaleMeasure a K L =
      volume.withDensity (fun v ↦ ENNReal.ofReal (localScalePDFReal a K L v)) := rfl

/-- Regularity and normalization conditions for a proper global--local local-scale prior density
$v \mapsto K v^{-a - 1} L(v) \mathbb{1}_{(0, \infty)}(v)$: positive $a, K, M > 0$, slow variation
of $L$ at $+\infty$, monotonicity and bounds $0 < L(u) \le M$ on $(0, \infty)$, and unit integral
$\int_0^\infty u^{-a - 1} L(u)\,du = K^{-1}$. -/
class IsGlobalLocalScalePrior (a K M : ℝ) (L : ℝ → ℝ) : Prop where
  a_pos : 0 < a
  K_pos : 0 < K
  M_pos : 0 < M
  slowlyVarying : Asymptotics.IsSlowlyVarying L
  monotoneOn : MonotoneOn L (Ioi 0)
  bounds : ∀ u > 0, 0 < L u ∧ L u ≤ M
  integrableOn : IntegrableOn (fun u ↦ u ^ (-a - 1) * L u) (Ioi 0) volume
  integral_eq_inv : ∫ u in Ioi 0, u ^ (-a - 1) * L u = K⁻¹

/-- Definitional unfolding of `IsGlobalLocalScalePrior`. -/
lemma isGlobalLocalScalePrior_def (a K M : ℝ) (L : ℝ → ℝ) :
    IsGlobalLocalScalePrior a K M L =
      (0 < a ∧ 0 < K ∧ 0 < M ∧ Asymptotics.IsSlowlyVarying L ∧
        MonotoneOn L (Ioi 0) ∧ (∀ u > 0, 0 < L u ∧ L u ≤ M) ∧
        IntegrableOn (fun u ↦ u ^ (-a - 1) * L u) (Ioi 0) volume ∧
        ∫ u in Ioi 0, u ^ (-a - 1) * L u = K⁻¹) := by
  ext
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Equivalence characterizing `IsGlobalLocalScalePrior`. -/
@[simp, grind =]
lemma isGlobalLocalScalePrior_iff {a K M : ℝ} {L : ℝ → ℝ} :
    IsGlobalLocalScalePrior a K M L ↔
      0 < a ∧ 0 < K ∧ 0 < M ∧ Asymptotics.IsSlowlyVarying L ∧ MonotoneOn L (Ioi 0) ∧
        (∀ u > 0, 0 < L u ∧ L u ≤ M) ∧
        IntegrableOn (fun u ↦ u ^ (-a - 1) * L u) (Ioi 0) volume ∧
        ∫ u in Ioi 0, u ^ (-a - 1) * L u = K⁻¹ := by
  rw [isGlobalLocalScalePrior_def]

namespace IsGlobalLocalScalePrior

variable {a K M : ℝ} {L : ℝ → ℝ}

/-- The density `localScalePDFReal a K L` is measurable for any `IsGlobalLocalScalePrior`. -/
lemma measurable_localScalePDFReal (h : IsGlobalLocalScalePrior a K M L) :
    Measurable (localScalePDFReal a K L) :=
  Papers.arxiv_2607_29498.measurable_localScalePDFReal a K h.monotoneOn
    fun u hu ↦ (h.bounds u hu).1.le

/-- The density `localScalePDFReal a K L` is nonnegative everywhere. -/
lemma localScalePDFReal_nonneg (h : IsGlobalLocalScalePrior a K M L) (v : ℝ) :
    0 ≤ localScalePDFReal a K L v :=
  Papers.arxiv_2607_29498.localScalePDFReal_nonneg h.K_pos.le (fun u hu ↦ (h.bounds u hu).1.le) v

/-- The density `localScalePDFReal a K L` is strictly positive on `(0, ∞)`. -/
lemma localScalePDFReal_pos_of_pos (h : IsGlobalLocalScalePrior a K M L) {v : ℝ} (hv : 0 < v) :
    0 < localScalePDFReal a K L v := by
  rw [localScalePDFReal_of_pos a K L hv]
  exact mul_pos (mul_pos h.K_pos (Real.rpow_pos_of_pos hv _)) (h.bounds v hv).1

/-- The density `localScalePDFReal a K L` is integrable over `ℝ`. -/
lemma integrable_localScalePDFReal (h : IsGlobalLocalScalePrior a K M L) :
    Integrable (localScalePDFReal a K L) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
      (fun v hv ↦ (localScalePDFReal_of_nonpos a K L hv).symm) measurableSet_Iic
  · refine IntegrableOn.congr_fun (h.integrableOn.const_mul K) (fun v hv ↦ ?_) measurableSet_Ioi
    rw [localScalePDFReal_of_pos a K L hv, mul_assoc]

/-- The density `localScalePDFReal a K L` integrates to `1` over `ℝ`. -/
theorem integral_localScalePDFReal_eq_one (h : IsGlobalLocalScalePrior a K M L) :
    ∫ v, localScalePDFReal a K L v = 1 := by
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
        (fun v hv ↦ (localScalePDFReal_of_nonpos a K L hv).symm) measurableSet_Iic)
      h.integrable_localScalePDFReal.integrableOn]
  have hzero : ∫ v in Iic (0 : ℝ), localScalePDFReal a K L v = 0 := by
    rw [setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun v ↦ h.localScalePDFReal_nonneg v)
      h.integrable_localScalePDFReal.integrableOn]
    filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
    exact localScalePDFReal_of_nonpos a K L hv
  have hpos : ∫ v in Ioi (0 : ℝ), localScalePDFReal a K L v = 1 := by
    calc ∫ v in Ioi (0 : ℝ), localScalePDFReal a K L v
        = ∫ v in Ioi (0 : ℝ), K * (v ^ (-a - 1) * L v) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
          rw [localScalePDFReal_of_pos a K L hv, mul_assoc]
      _ = K * ∫ v in Ioi (0 : ℝ), v ^ (-a - 1) * L v := integral_const_mul K _
      _ = K * K⁻¹ := by rw [h.integral_eq_inv]
      _ = 1 := mul_inv_cancel₀ h.K_pos.ne'
  rw [hzero, zero_add, hpos]

/-- Under `IsGlobalLocalScalePrior`, `localScaleMeasure a K L` is a probability measure. -/
theorem isProbabilityMeasure_localScaleMeasure (h : IsGlobalLocalScalePrior a K M L) :
    IsProbabilityMeasure (localScaleMeasure a K L) where
  measure_univ := by
    rw [localScaleMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable_localScalePDFReal
        (ae_of_all _ fun v ↦ h.localScalePDFReal_nonneg v),
      h.integral_localScalePDFReal_eq_one, ENNReal.ofReal_one]

/-- `localScaleMeasure a K L` is almost surely supported on `(0, ∞)`. -/
theorem ae_pos_localScaleMeasure (a K : ℝ) (L : ℝ → ℝ) :
    ∀ᵐ v ∂(localScaleMeasure a K L), 0 < v := by
  rw [ae_iff, localScaleMeasure_def, show {v : ℝ | ¬0 < v} = Iic (0 : ℝ) by ext; simp,
    withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
  simp [localScalePDFReal_of_nonpos a K L hv]

/-- Under `IsGlobalLocalScalePrior`, `u ↦ (1 + u * τ ^ 2) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u`
is integrable on `(0, ∞)` for every `τ : ℝ`. -/
theorem integrableOn_one_add_mul_sq_rpow_neg_half (h : IsGlobalLocalScalePrior a K M L)
    (τ : ℝ) :
    IntegrableOn (fun u ↦ (1 + u * τ ^ 2) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u) (Ioi 0) := by
  have hL : Measurable (fun u : ℝ ↦ if 0 < u then L u else 0) :=
    measurable_posTrunc_of_monotoneOn h.monotoneOn fun u hu ↦ (h.bounds u hu).1.le
  have h1 : Measurable (fun u : ℝ ↦ (1 + u * τ ^ 2) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) *
      (if 0 < u then L u else 0)) :=
    (((measurable_const.add (measurable_id.mul_const (τ ^ 2))).pow_const (-(1 / 2 : ℝ))).mul
      (measurable_id.pow_const (-a - 1))).mul hL
  refine h.integrableOn.mono' ?_ ?_
  · refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp [mem_Ioi.mp hu]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hL_pos : 0 < L u := (h.bounds u hu_pos).1
    have h1u : 1 ≤ 1 + u * τ ^ 2 := le_add_of_nonneg_right (mul_nonneg hu_pos.le (sq_nonneg τ))
    have hpow_le : (1 + u * τ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (zero_le_one.trans h1u)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1u (by norm_num))
    have hpow_pos : 0 < (1 + u * τ ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le h1u) _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hpow_pos.le
        (Real.rpow_nonneg hu_pos.le _)) hL_pos.le), mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hu_pos.le _) hL_pos.le) hpow_le

/-- Strict positivity of the baseline integral
`∫ u in Ioi 0, (1 + u) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u` for any
`IsGlobalLocalScalePrior a K M L`. -/
theorem setIntegral_one_add_rpow_neg_half_pos (h : IsGlobalLocalScalePrior a K M L) :
    0 < ∫ u in Ioi 0, (1 + u) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u := by
  have hint : IntegrableOn (fun u ↦ (1 + u) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u) (Ioi 0) := by
    simpa only [one_pow, mul_one] using h.integrableOn_one_add_mul_sq_rpow_neg_half 1
  rw [integral_pos_iff_support_of_nonneg_ae ?_ hint]
  · have hsup : Ioi (0 : ℝ) ⊆
        Function.support (fun u ↦ (1 + u) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u) := by
      intro u hu
      have hu_pos : 0 < u := hu
      have hval : 0 < (1 + u) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
            (Real.rpow_pos_of_pos hu_pos _))
          (h.bounds u hu_pos).1
      exact hval.ne'
    have hvol : 0 < volume.restrict (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) := by
      rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi]
      exact pos_iff_ne_zero.mpr ENNReal.top_ne_zero
    exact hvol.trans_le (measure_mono hsup)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hu_pos.le _))
      (h.bounds u hu_pos).1.le

/-- Shared denominator lower bound (`eq:l1-exp-3` / `eq:l1-ig-3`): for `0 ≤ τ ≤ 1`,
`∫ u in Ioi 0, (1 + u) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u ≤
  ∫ u in Ioi 0, (1 + u * τ ^ 2) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u`. -/
theorem setIntegral_one_add_mul_sq_ge (h : IsGlobalLocalScalePrior a K M L)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ u in Ioi 0, (1 + u) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u ≤
      ∫ u in Ioi 0, (1 + u * τ ^ 2) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u := by
  have hτsq : τ ^ 2 ≤ 1 := by nlinarith
  have hint1 : IntegrableOn (fun u ↦ (1 + u) ^ (-(1 / 2 : ℝ)) * u ^ (-a - 1) * L u) (Ioi 0) := by
    simpa only [one_pow, mul_one] using h.integrableOn_one_add_mul_sq_rpow_neg_half 1
  have hint2 := h.integrableOn_one_add_mul_sq_rpow_neg_half τ
  refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := hu
  have h1 : 0 < 1 + u * τ ^ 2 := by positivity
  have hle : 1 + u * τ ^ 2 ≤ 1 + u := by nlinarith
  have hrpow : (1 + u) ^ (-(1 / 2 : ℝ)) ≤ (1 + u * τ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg h1.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow h1.le hle (by norm_num))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hu_pos.le _))
    (h.bounds u hu_pos).1.le

/-- Integrability on `(0, ∞)` of `u ↦ u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ (-a - 1) * L u`
for `τ ≠ 0` under `IsGlobalLocalScalePrior a K M L`. -/
theorem integrableOn_mul_one_add_mul_sq_rpow_neg_three_halves
    (h : IsGlobalLocalScalePrior a K M L) {τ : ℝ} (hτ : τ ≠ 0) :
    IntegrableOn (fun u ↦ u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ (-a - 1) * L u)
      (Ioi 0) := by
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
  have hL : Measurable (fun u : ℝ ↦ if 0 < u then L u else 0) :=
    measurable_posTrunc_of_monotoneOn h.monotoneOn fun u hu ↦ (h.bounds u hu).1.le
  have hmeas : Measurable (fun u : ℝ ↦
      u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ (-a - 1) * (if 0 < u then L u else 0)) :=
    ((measurable_id.mul
      ((measurable_const.add (measurable_id.mul_const (τ ^ 2))).pow_const (-(3 / 2 : ℝ)))).mul
      (measurable_id.pow_const (-a - 1))).mul hL
  refine (IntegrableOn.congr_fun (h.integrableOn.const_mul (τ ^ 2)⁻¹)
    (fun u _ ↦ rfl) measurableSet_Ioi).mono' ?_ ?_
  · refine hmeas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp [mem_Ioi.mp hu]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have h1u : 1 ≤ 1 + u * τ ^ 2 := le_add_of_nonneg_right (mul_nonneg hu_pos.le hτ2.le)
    have hL_pos : 0 < L u := (h.bounds u hu_pos).1
    have hrpow_le : (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 + u * τ ^ 2) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1u (by norm_num)
    have hbd : u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (τ ^ 2)⁻¹ := by
      calc u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ))
          ≤ u * (1 + u * τ ^ 2) ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hrpow_le hu_pos.le
        _ = u / (1 + u * τ ^ 2) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ u / (u * τ ^ 2) :=
          div_le_div_of_nonneg_left hu_pos.le (mul_pos hu_pos hτ2) (by linarith)
        _ = (τ ^ 2)⁻¹ := by field_simp [hu_pos.ne', hτ2.ne']
    have hnonneg : 0 ≤ u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ (-a - 1) * L u :=
      mul_nonneg (mul_nonneg (mul_nonneg hu_pos.le (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg hu_pos.le _)) hL_pos.le
    rw [Real.norm_of_nonneg hnonneg, mul_assoc (u * _)]
    exact mul_le_mul_of_nonneg_right hbd
      (mul_nonneg (Real.rpow_nonneg hu_pos.le _) hL_pos.le)

/-- Shared numerator upper bound (`eq:l1-exp-4` / `eq:l1-ig-4`): for any `τ > 0` and any
`η` with `0 < η < min a (1 / 2)`,
`∫ u in Ioi 0, u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ (-a - 1) * L u ≤
  K⁻¹ + M * τ ^ (-2 + 2 * η) / (a - η)`. -/
theorem setIntegral_mul_one_add_mul_sq_le (h : IsGlobalLocalScalePrior a K M L)
    {τ η : ℝ} (hτ : 0 < τ) (hη0 : 0 < η) (hη_lt : η < min a (1 / 2)) :
    ∫ u in Ioi 0, u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ (-a - 1) * L u ≤
      K⁻¹ + M * τ ^ (-2 + 2 * η) / (a - η) := by
  have hηa : η < a := hη_lt.trans_le (min_le_left _ _)
  have hηhalf : η < 1 / 2 := hη_lt.trans_le (min_le_right _ _)
  have hsub_pos : 0 < a - η := sub_pos.mpr hηa
  let f : ℝ → ℝ := fun u ↦ u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ (-a - 1) * L u
  have hf_int : IntegrableOn f (Ioi 0) :=
    h.integrableOn_mul_one_add_mul_sq_rpow_neg_three_halves hτ.ne'
  have hsplit : ∫ u in Ioi 0, f u = (∫ u in Ioc 0 1, f u) + ∫ u in Ioi 1, f u := by
    have h1 : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← h1]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi zero_le_one))
  have hleft : ∫ u in Ioc 0 1, f u ≤ K⁻¹ := by
    have h_le : ∫ u in Ioc 0 1, f u ≤ ∫ u in Ioc 0 1, u ^ (-a - 1) * L u := by
      refine setIntegral_mono_on (hf_int.mono_set Ioc_subset_Ioi_self)
        (h.integrableOn.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
      have hu_pos : 0 < u := hu.1
      have hu_le : u ≤ 1 := hu.2
      have h1u : 1 ≤ 1 + u * τ ^ 2 := le_add_of_nonneg_right (mul_nonneg hu_pos.le (sq_nonneg τ))
      have hrpow_le : (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (zero_le_one.trans h1u)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1u (by norm_num))
      have hL_nn : 0 ≤ L u := (h.bounds u hu_pos).1.le
      calc f u = (u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ))) * (u ^ (-a - 1) * L u) := by
            simp only [f]; ring
        _ ≤ 1 * (u ^ (-a - 1) * L u) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hu_pos.le _) hL_nn)
          calc u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ u * 1 :=
                mul_le_mul_of_nonneg_left hrpow_le hu_pos.le
            _ ≤ 1 := by linarith
        _ = u ^ (-a - 1) * L u := one_mul _
    calc ∫ u in Ioc 0 1, f u ≤ ∫ u in Ioc 0 1, u ^ (-a - 1) * L u := h_le
      _ ≤ ∫ u in Ioi 0, u ^ (-a - 1) * L u := by
        refine setIntegral_mono_set h.integrableOn ?_
          (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _) (h.bounds u hu).1.le
      _ = K⁻¹ := h.integral_eq_inv
  have hright : ∫ u in Ioi 1, f u ≤ M * τ ^ (-2 + 2 * η) / (a - η) := by
    let g : ℝ → ℝ := fun u ↦ M * τ ^ (-2 + 2 * η) * u ^ (-a - 1 + η)
    have hg_int : IntegrableOn g (Ioi 1) := by
      have hexp : -a - 1 + η < -1 := by linarith
      exact (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (M * τ ^ (-2 + 2 * η))
    have h_dom : ∫ u in Ioi 1, f u ≤ ∫ u in Ioi 1, g u := by
      refine setIntegral_mono_on (hf_int.mono_set (Ioi_subset_Ioi zero_le_one)) hg_int
        measurableSet_Ioi fun u hu ↦ ?_
      have hu1 : 1 < u := hu
      have hu_pos : 0 < u := zero_lt_one.trans hu1
      have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ.ne'
      have huτ_pos : 0 < u * τ ^ 2 := mul_pos hu_pos hτ2_pos
      have h1uτ : 1 ≤ 1 + u * τ ^ 2 := le_add_of_nonneg_right huτ_pos.le
      have hpow1 : (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (u * τ ^ 2) ^ (-1 + η) := by
        have h1 : (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 + u * τ ^ 2) ^ (-1 + η) :=
          Real.rpow_le_rpow_of_exponent_le h1uτ (by linarith)
        have h2 : (1 + u * τ ^ 2) ^ (-1 + η) ≤ (u * τ ^ 2) ^ (-1 + η) := by
          rw [show -1 + η = -(1 - η) by ring, Real.rpow_neg (zero_le_one.trans h1uτ),
            Real.rpow_neg huτ_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos huτ_pos _)
            (Real.rpow_le_rpow huτ_pos.le (by linarith) (by linarith))
        exact h1.trans h2
      have hτ_pow : (τ ^ 2) ^ (-1 + η) = τ ^ (-2 + 2 * η) := by
        rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ.le]
        congr 1
        norm_num
        ring
      have hu_alg : u * u ^ (-1 + η) * u ^ (-a - 1) = u ^ (-a - 1 + η) := by
        calc u * u ^ (-1 + η) * u ^ (-a - 1)
            = u ^ (1 : ℝ) * u ^ (-1 + η) * u ^ (-a - 1) := by rw [Real.rpow_one]
          _ = u ^ (1 + (-1 + η)) * u ^ (-a - 1) := by rw [← Real.rpow_add hu_pos]
          _ = u ^ (1 + (-1 + η) + (-a - 1)) := by rw [← Real.rpow_add hu_pos]
          _ = u ^ (-a - 1 + η) := by ring_nf
      calc f u = u * (1 + u * τ ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ (-a - 1) * L u := rfl
        _ ≤ u * (u * τ ^ 2) ^ (-1 + η) * u ^ (-a - 1) * M := by
          refine mul_le_mul ?_ (h.bounds u hu_pos).2 (h.bounds u hu_pos).1.le ?_
          · refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow1 hu_pos.le) (Real.rpow_nonneg hu_pos.le _)
          · exact mul_nonneg (mul_nonneg hu_pos.le (Real.rpow_nonneg huτ_pos.le _))
              (Real.rpow_nonneg hu_pos.le _)
        _ = M * (τ ^ 2) ^ (-1 + η) * (u * u ^ (-1 + η) * u ^ (-a - 1)) := by
          rw [Real.mul_rpow hu_pos.le hτ2_pos.le]; ring
        _ = g u := by rw [hτ_pow, hu_alg]
    have hg_eval : ∫ u in Ioi 1, g u = M * τ ^ (-2 + 2 * η) / (a - η) := by
      simp only [g, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -a - 1 + η < -1)
        zero_lt_one, Real.one_rpow]
      have hden : -a - 1 + η + 1 = -(a - η) := by ring
      rw [hden]
      field_simp [hsub_pos.ne']
    exact h_dom.trans_eq hg_eval
  linarith

end IsGlobalLocalScalePrior

end LocalScalePriors

/-! ### 2. TPBN and Horseshoe Benchmark Prior Instantiations -/

section TPBNAndHorseshoe

/-- The bounded slowly varying component $u \mapsto (1 + u^{-1})^{-a - b}$ (for $u > 0$, $0$
otherwise) representing the three-parameter beta normal (TPBN) local-scale prior in the form
$K u^{-a - 1} L(u)$. -/
def tpbnSlowlyVarying (a b u : ℝ) : ℝ :=
  if 0 < u then (1 + u⁻¹) ^ (-a - b) else 0

/-- Definitional unfolding of `tpbnSlowlyVarying`. -/
lemma tpbnSlowlyVarying_def (a b u : ℝ) :
    tpbnSlowlyVarying a b u = if 0 < u then (1 + u⁻¹) ^ (-a - b) else 0 := rfl

/-- Evaluation of `tpbnSlowlyVarying` for positive argument `u > 0`. -/
@[simp, grind =]
lemma tpbnSlowlyVarying_of_pos (a b : ℝ) {u : ℝ} (hu : 0 < u) :
    tpbnSlowlyVarying a b u = (1 + u⁻¹) ^ (-a - b) := by
  simp [tpbnSlowlyVarying_def, hu]

/-- Evaluation of `tpbnSlowlyVarying` for nonpositive argument `u ≤ 0`. -/
@[simp, grind =]
lemma tpbnSlowlyVarying_of_nonpos (a b : ℝ) {u : ℝ} (hu : u ≤ 0) :
    tpbnSlowlyVarying a b u = 0 := by
  simp [tpbnSlowlyVarying_def, hu]

/-- The normalizing constant $K_{a, b} = B(b, a)^{-1}$ for the TPBN local-scale prior. -/
def tpbnNormConst (a b : ℝ) : ℝ := (ProbabilityTheory.beta b a)⁻¹

/-- Definitional unfolding of `tpbnNormConst`. -/
lemma tpbnNormConst_def (a b : ℝ) :
    tpbnNormConst a b = (ProbabilityTheory.beta b a)⁻¹ := rfl

/-- Positivity of `tpbnNormConst a b` for `0 < a` and `0 < b`. -/
lemma tpbnNormConst_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < tpbnNormConst a b :=
  inv_pos.mpr (ProbabilityTheory.beta_pos hb ha)

/-- Pointwise identity identifying the TPBN `localScalePDFReal` with TauCeti's
`betaPrimePDFReal b a`. -/
theorem localScalePDFReal_tpbn_eq_betaPrimePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : ℝ) :
    localScalePDFReal a (tpbnNormConst a b) (tpbnSlowlyVarying a b) v = betaPrimePDFReal b a v := by
  by_cases hv : 0 < v
  · rw [localScalePDFReal_of_pos _ _ _ hv, tpbnSlowlyVarying_of_pos _ _ hv, tpbnNormConst_def,
      betaPrimePDFReal_of_pos hb ha hv]
    have hsum : 1 + v⁻¹ = (1 + v) * v⁻¹ := by field_simp [hv.ne']; ring
    rw [hsum, Real.mul_rpow (by linarith) (inv_nonneg.mpr hv.le), Real.inv_rpow hv.le,
      ← Real.rpow_neg hv.le, show -(-a - b) = a + b by ring]
    have hpow : v ^ (-a - 1) * v ^ (a + b) = v ^ (b - 1) := by
      rw [← Real.rpow_add hv]
      congr 1
      ring
    calc (ProbabilityTheory.beta b a)⁻¹ * v ^ (-a - 1) * ((1 + v) ^ (-a - b) * v ^ (a + b))
        = (v ^ (-a - 1) * v ^ (a + b)) * (1 + v) ^ (-a - b) / ProbabilityTheory.beta b a := by ring
      _ = v ^ (b - 1) * (1 + v) ^ (-b - a) / ProbabilityTheory.beta b a := by
        rw [hpow, show -a - b = -b - a by ring]
  · have hv' : v ≤ 0 := not_lt.mp hv
    rw [localScalePDFReal_of_nonpos _ _ _ hv', betaPrimePDFReal_of_nonpos hv']

/-- Measure-level identity identifying the TPBN `localScaleMeasure` with TauCeti's
`betaPrimeMeasure b a`. -/
theorem localScaleMeasure_tpbn_eq_betaPrimeMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    localScaleMeasure a (tpbnNormConst a b) (tpbnSlowlyVarying a b) = betaPrimeMeasure b a := by
  rw [localScaleMeasure_def, betaPrimeMeasure_eq_withDensity]
  congr 1
  ext v
  rw [betaPrimePDF_eq_ofReal, localScalePDFReal_tpbn_eq_betaPrimePDFReal ha hb v]

/-- Instantiation of `IsGlobalLocalScalePrior` for the TPBN family (`a > 0`, `b > 0`, `M = 1`). -/
theorem isGlobalLocalScalePrior_tpbn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsGlobalLocalScalePrior a (tpbnNormConst a b) 1 (tpbnSlowlyVarying a b) := by
  have hK_pos : 0 < tpbnNormConst a b := tpbnNormConst_pos ha hb
  have hbounds : ∀ u > 0, 0 < tpbnSlowlyVarying a b u ∧ tpbnSlowlyVarying a b u ≤ 1 := by
    intro u hu
    rw [tpbnSlowlyVarying_of_pos _ _ hu]
    have hbase : 1 ≤ 1 + u⁻¹ := by linarith [inv_pos.mpr hu]
    have hpow_pos : 0 < (1 + u⁻¹) ^ (-a - b) := Real.rpow_pos_of_pos (by linarith) _
    have hpow_le : (1 + u⁻¹) ^ (-a - b) ≤ 1 := by
      rw [show -a - b = -(a + b) by ring, Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hbase (add_pos ha hb).le)
    exact ⟨hpow_pos, hpow_le⟩
  have hmono : MonotoneOn (tpbnSlowlyVarying a b) (Ioi 0) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    rw [tpbnSlowlyVarying_of_pos _ _ hx_pos, tpbnSlowlyVarying_of_pos _ _ hy_pos,
      show -a - b = -(a + b) by ring, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
    refine Real.rpow_le_rpow (by positivity) ?_ (add_pos ha hb).le
    linarith [inv_anti₀ hx_pos hxy]
  have hsv : Asymptotics.IsSlowlyVarying (tpbnSlowlyVarying a b) := by
    refine Asymptotics.IsSlowlyVarying.of_tendsto_nhds zero_lt_one ?_
    have hlim_base : Tendsto (fun u : ℝ ↦ 1 + u⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    rw [add_zero] at hlim_base
    have hlim_pow : Tendsto (fun u : ℝ ↦ (1 + u⁻¹) ^ (-a - b)) atTop (𝓝 (1 ^ (-a - b))) :=
      hlim_base.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hlim_pow
    refine hlim_pow.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    exact (tpbnSlowlyVarying_of_pos _ _ hu).symm
  have hbp_prob : IsProbabilityMeasure (betaPrimeMeasure b a) :=
    isProbabilityMeasure_betaPrimeMeasure hb ha
  have hbp_int : Integrable (betaPrimePDFReal b a) := by
    refine ⟨(measurable_betaPrimePDFReal b a).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h1 : (∫⁻ x, ‖betaPrimePDFReal b a x‖ₑ) = ∫⁻ x, betaPrimePDF b a x := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_of_nonneg (betaPrimePDFReal_nonneg b a x), betaPrimePDF_eq_ofReal]
    rw [h1, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← betaPrimeMeasure_eq_withDensity, measure_univ]
    exact ENNReal.one_lt_top
  have hbp_eq_one : ∫ v, betaPrimePDFReal b a v = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (betaPrimePDFReal_nonneg b a))
      (measurable_betaPrimePDFReal b a).aestronglyMeasurable]
    have h1 : (∫⁻ v, ENNReal.ofReal (betaPrimePDFReal b a v)) = 1 := by
      simp_rw [← betaPrimePDF_eq_ofReal]
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← betaPrimeMeasure_eq_withDensity, measure_univ]
    rw [h1, ENNReal.toReal_one]
  have hint_pdf : Integrable (localScalePDFReal a (tpbnNormConst a b) (tpbnSlowlyVarying a b)) :=
    hbp_int.congr (ae_of_all _ fun v ↦
      (localScalePDFReal_tpbn_eq_betaPrimePDFReal ha hb v).symm)
  have hint_on : IntegrableOn (fun u ↦ u ^ (-a - 1) * tpbnSlowlyVarying a b u) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hint_pdf.integrableOn.const_mul (tpbnNormConst a b)⁻¹)
      (fun u hu ↦ ?_) measurableSet_Ioi
    rw [localScalePDFReal_of_pos _ _ _ hu]
    field_simp [hK_pos.ne']
  have hint_eq : ∫ u in Ioi 0, u ^ (-a - 1) * tpbnSlowlyVarying a b u = (tpbnNormConst a b)⁻¹ := by
    have hIic : ∫ v in Iic (0 : ℝ), betaPrimePDFReal b a v = 0 := by
      rw [setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (betaPrimePDFReal_nonneg b a))
        hbp_int.integrableOn]
      filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
      exact betaPrimePDFReal_of_nonpos hv b a
    have hIoi_one : ∫ v in Ioi (0 : ℝ), betaPrimePDFReal b a v = 1 := by
      have hunion := setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
        hbp_int.integrableOn hbp_int.integrableOn
      rw [Iic_union_Ioi, setIntegral_univ, hbp_eq_one, hIic, zero_add] at hunion
      exact hunion.symm
    calc ∫ u in Ioi 0, u ^ (-a - 1) * tpbnSlowlyVarying a b u
        = (tpbnNormConst a b)⁻¹ *
            ∫ u in Ioi 0, localScalePDFReal a (tpbnNormConst a b) (tpbnSlowlyVarying a b) u := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          rw [localScalePDFReal_of_pos _ _ _ hu]
          field_simp [hK_pos.ne']
      _ = (tpbnNormConst a b)⁻¹ * ∫ u in Ioi 0, betaPrimePDFReal b a u := by
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
          localScalePDFReal_tpbn_eq_betaPrimePDFReal ha hb u
      _ = (tpbnNormConst a b)⁻¹ := by rw [hIoi_one, mul_one]
  exact ⟨ha, hK_pos, zero_lt_one, hsv, hmono, hbounds, hint_on, hint_eq⟩

/-- The slowly varying factor $u \mapsto (1 + u^{-1})^{-1}$ (for $u > 0$) for the horseshoe prior
($a = b = 1 / 2$). -/
def horseshoeSlowlyVarying : ℝ → ℝ := tpbnSlowlyVarying (1 / 2) (1 / 2)

/-- Definitional unfolding of `horseshoeSlowlyVarying`. -/
lemma horseshoeSlowlyVarying_def :
    horseshoeSlowlyVarying = tpbnSlowlyVarying (1 / 2) (1 / 2) := rfl

/-- Pointwise evaluation of `horseshoeSlowlyVarying` for `u > 0`. -/
@[simp, grind =]
lemma horseshoeSlowlyVarying_of_pos {u : ℝ} (hu : 0 < u) :
    horseshoeSlowlyVarying u = (1 + u⁻¹)⁻¹ := by
  rw [horseshoeSlowlyVarying_def, tpbnSlowlyVarying_of_pos _ _ hu]
  norm_num [Real.rpow_neg_one]

/-- Exact evaluation `tpbnNormConst (1 / 2) (1 / 2) = π⁻¹` via `Γ(1 / 2) = √π`. -/
theorem tpbnNormConst_half_half : tpbnNormConst (1 / 2) (1 / 2) = Real.pi⁻¹ := by
  rw [tpbnNormConst_def, ProbabilityTheory.beta]
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
  rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]

/-- The horseshoe local-scale prior satisfies `IsGlobalLocalScalePrior (1 / 2) Real.pi⁻¹ 1`. -/
theorem isGlobalLocalScalePrior_horseshoe :
    IsGlobalLocalScalePrior (1 / 2) Real.pi⁻¹ 1 horseshoeSlowlyVarying := by
  simpa only [tpbnNormConst_half_half, horseshoeSlowlyVarying_def] using
    isGlobalLocalScalePrior_tpbn (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)

end TPBNAndHorseshoe

/-! ### 3. Shrinkage Factor -/

section ShrinkageFactor

/-- The shrinkage factor $\kappa(\tau, v) = (1 + v \tau^2)^{-1}$ corresponding to global scale
$\tau$ and local scale $v = \lambda^2$. -/
def shrinkageKappa (τ lamSq : ℝ) : ℝ := (1 + lamSq * τ ^ 2)⁻¹

/-- Definitional unfolding of `shrinkageKappa`. -/
lemma shrinkageKappa_def (τ lamSq : ℝ) :
    shrinkageKappa τ lamSq = (1 + lamSq * τ ^ 2)⁻¹ := rfl

/-- Positivity of `shrinkageKappa τ v` when `0 ≤ v`. -/
lemma shrinkageKappa_pos (τ : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 < shrinkageKappa τ v := by
  rw [shrinkageKappa_def]
  positivity

/-- Nonnegativity of `shrinkageKappa τ v` when `0 ≤ v`. -/
lemma shrinkageKappa_nonneg (τ : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ shrinkageKappa τ v :=
  (shrinkageKappa_pos τ hv).le

/-- Upper bound `shrinkageKappa τ v ≤ 1` when `0 ≤ v`. -/
lemma shrinkageKappa_le_one (τ : ℝ) {v : ℝ} (hv : 0 ≤ v) : shrinkageKappa τ v ≤ 1 := by
  rw [shrinkageKappa_def]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hv (sq_nonneg τ)))

/-- Strict upper bound `shrinkageKappa τ v < 1` when `0 < τ` and `0 < v`. -/
lemma shrinkageKappa_lt_one {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v) : shrinkageKappa τ v < 1 := by
  rw [shrinkageKappa_def]
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (mul_pos hv (sq_pos_of_pos hτ)))

/-- Complementary weight identity `1 - shrinkageKappa τ v = (v * τ ^ 2) / (1 + v * τ ^ 2)` when
`0 < 1 + v * τ ^ 2`. -/
lemma one_sub_shrinkageKappa {τ v : ℝ} (hpos : 0 < 1 + v * τ ^ 2) :
    1 - shrinkageKappa τ v = v * τ ^ 2 / (1 + v * τ ^ 2) := by
  rw [shrinkageKappa_def]
  field_simp [hpos.ne']
  ring

/-- Nonnegativity of `1 - shrinkageKappa τ v` when `0 ≤ v`. -/
lemma one_sub_shrinkageKappa_nonneg (τ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ 1 - shrinkageKappa τ v :=
  sub_nonneg.mpr (shrinkageKappa_le_one τ hv)

/-- Upper bound `1 - shrinkageKappa τ v ≤ 1` when `0 ≤ v`. -/
lemma one_sub_shrinkageKappa_le_one (τ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    1 - shrinkageKappa τ v ≤ 1 := by
  linarith [shrinkageKappa_nonneg τ hv]

/-- Strict-threshold equivalence `u < shrinkageKappa τ v ↔ v < (1 - u) / (u * τ ^ 2)` for
`0 < u`, `0 < τ`, and `0 ≤ v`. -/
lemma lt_shrinkageKappa_iff {u τ v : ℝ} (hu0 : 0 < u) (hτ : 0 < τ)
    (hv0 : 0 ≤ v) : u < shrinkageKappa τ v ↔ v < (1 - u) / (u * τ ^ 2) := by
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hden : 0 < 1 + v * τ ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv0 hτ2.le)
  rw [shrinkageKappa_def, lt_inv_comm₀ hu0 hden, lt_div_iff₀ (mul_pos hu0 hτ2),
    ← mul_lt_mul_iff_right₀ hu0]
  have h1 : u⁻¹ * u = 1 := inv_mul_cancel₀ hu0.ne'
  constructor
  · intro h
    nlinarith [h, h1]
  · intro h
    nlinarith [h, h1]

end ShrinkageFactor

end Papers.arxiv_2607_29498
