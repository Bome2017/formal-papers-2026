module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Gaussian Half-Space Moments, Quadratic Forms, and Exponential Jensen Rigidity

This module establishes three reusable probabilistic ingredients used in the analysis of antithetic
randomization for cross-validation:

1. **Gaussian half-space first-moment identities**: exact truncated first moments for the
   univariate standard normal law and for isotropic centered multivariate Gaussian vectors over
   open affine half-spaces `{x | b < ⟪c, ω x⟫_ℝ}` and `{x | ⟪c, ω x⟫_ℝ < b}`, together with
   inner-product and coordinatewise projections.
2. **Gaussian quadratic form moments**: `MemLp` integrability in `L²`, exact expectation, and
   exact variance of symmetric quadratic forms `x ↦ (Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp` for
   `Z ∼ N(0, σ² I)`.
3. **Exponential Jensen equality and quadratic-form determination**: almost-sure constancy from
   equality in Jensen's inequality for `t ↦ exp (-t)`, almost-sure equality of symmetric random
   matrices determined by almost-sure equality of their quadratic forms, and the explicit
   characteristic function of `multivariateGaussian 0 S`.

## Main declarations

- `integral_indicator_gt_gaussianReal`,
  `integral_indicator_lt_gaussianReal`: truncated first moments of the
  standard normal distribution over `(u, ∞)` and `(-∞, u)`.
- `integrable_indicator_gt_gaussian`,
  `integrable_indicator_lt_gaussian`,
  `integral_indicator_gt_gaussian`,
  `integral_indicator_lt_gaussian`,
  `integral_inner_indicator_gt_gaussian`,
  `integral_inner_indicator_lt_gaussian`,
  `integral_eval_indicator_gt_gaussian`,
  `integral_eval_indicator_lt_gaussian`: isotropic multivariate Gaussian
  half-space first-moment identities and linear/coordinatewise projections.
- `memLp_two_dotProduct_mulVec_gaussian`,
  `integral_dotProduct_mulVec_gaussian`,
  `variance_dotProduct_mulVec_gaussian`: `L²` integrability, mean, and
  variance of quadratic forms of isotropic centered Gaussian vectors.
- `ae_eq_const_of_integral_exp_neg_eq`,
  `isSymm_ae_eq_of_quadForm_ae_eq`,
  `charFun_multivariateGaussian_zero_apply`: strict-convexity equality case
  for `exp (-·)`, quadratic-form determination of symmetric matrices, and the centered
  multivariate Gaussian characteristic function.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Appendix A.4 (lines 1041–1050
  and 1309–1331): quadratic-form expectation and variance formulas, characteristic-function
  identity, Jensen equality for `exp (-·)`, and polarization determination of `G_M`.
- `main.tex` (`arXiv:2608.08089`), Appendix B (lines 2053–2108,
  `\eqref{eq:gaussian-upper-halfspace-moment}` and `\eqref{eq:gaussian-lower-halfspace-moment}`):
  univariate truncated normal moments and multivariate Gaussian half-space first-moment
  identities.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2608_08089

/-! ### 1. Univariate and Multivariate Gaussian Half-Space Identities -/

section GaussianHalfSpace

/-- Upper truncated first moment of the standard normal distribution:
`∫ z, (if u < z then z else 0) ∂gaussianReal 0 1 = gaussianPDFReal 0 1 u`. -/
theorem integral_indicator_gt_gaussianReal (u : ℝ) :
    ∫ z : ℝ, (if u < z then z else 0) ∂gaussianReal 0 1 = gaussianPDFReal 0 1 u := by
  have hrew : (fun z : ℝ ↦ if u < z then z else 0) = (Ioi u).indicator id := by
    ext z
    simp [Set.indicator_apply]
  have hind : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (Ioi u).indicator id z) =
      (Ioi u).indicator (fun z ↦ z * gaussianPDFReal 0 1 z) := by
    ext z
    by_cases hz : z ∈ Ioi u <;> simp [hz, mul_comm]
  have hint_all : Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
    have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
    have h2 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp h1
    refine h2.congr (ae_of_all _ fun z ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hderiv : ∀ z ∈ Ici u,
      HasDerivAt (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) (z * gaussianPDFReal 0 1 z) z := by
    intro z _
    have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).neg
    convert h using 1
    simp
  have htend : Tendsto (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) atTop atBot := by
      have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact Filter.tendsto_neg_atTop_atBot.comp (hpow.atTop_div_const two_pos)
    have hexp : Tendsto (fun t : ℝ ↦ -(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)))
        atTop (𝓝 (-(Real.sqrt (2 * Real.pi))⁻¹ * 0)) :=
      (Real.tendsto_exp_atBot.comp hsq).const_mul _
    rw [mul_zero] at hexp
    refine hexp.congr fun t ↦ ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    ring
  rw [hrew, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  rw [hind, integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_all.integrableOn htend]
  ring

/-- Lower truncated first moment of the standard normal distribution:
`∫ z, (if z < u then z else 0) ∂gaussianReal 0 1 = -gaussianPDFReal 0 1 u`. -/
theorem integral_indicator_lt_gaussianReal (u : ℝ) :
    ∫ z : ℝ, (if z < u then z else 0) ∂gaussianReal 0 1 = -gaussianPDFReal 0 1 u := by
  have hnull := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hae : (fun z : ℝ ↦ (if u < z then z else 0) + (if z < u then z else 0)) =ᵐ[gaussianReal 0 1]
      id := by
    have hne : ∀ᵐ z ∂gaussianReal 0 1, z ≠ u := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hne] with z hz
    rcases lt_trichotomy z u with hlt | rfl | hgt
    · simp [hlt, hlt.not_gt]
    · exact (hz rfl).elim
    · simp [hgt, hgt.not_gt]
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hgt_int : Integrable (fun z : ℝ ↦ if u < z then z else 0) (gaussianReal 0 1) := by
    refine hid.mono ((measurable_id.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    split_ifs <;> simp
  have hlt_int : Integrable (fun z : ℝ ↦ if z < u then z else 0) (gaussianReal 0 1) := by
    refine hid.mono ((measurable_id.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    split_ifs <;> simp
  have hsum : (∫ z : ℝ, (if u < z then z else 0) ∂gaussianReal 0 1) +
      (∫ z : ℝ, (if z < u then z else 0) ∂gaussianReal 0 1) = 0 := by
    rw [← integral_add hgt_int hlt_int, integral_congr_ae hae]
    simp only [id_eq]
    exact integral_id_gaussianReal
  rw [integral_indicator_gt_gaussianReal] at hsum
  linarith

private lemma inner_hasLaw_gaussianReal_of_hasLaw_multivariateGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {c : EuclideanSpace ℝ (Fin n)}
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    HasLaw (fun x ↦ ⟪c, ω x⟫_ℝ)
      ((gaussianReal 0 1).map (fun z : ℝ ↦ (σ * ‖c‖) * z)) P := by
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ c
  have hmapL : (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map L =
      gaussianReal 0 (NNReal.mk ((σ * ‖c‖) ^ 2) (sq_nonneg _)) := by
    rw [IsGaussian.map_eq_gaussianReal L, L.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
    congr 1
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), NNReal.coe_mk]
    change Var[fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪c, u⟫_ℝ;
        multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))] = (σ * ‖c‖) ^ 2
    rw [← covariance_self (X := fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪c, u⟫_ℝ) (by fun_prop),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    simp only [Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [show c.ofLp ⬝ᵥ c.ofLp = ‖c‖ ^ 2 by
      simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq c).symm]
    ring
  have hscale : (gaussianReal 0 1).map (fun z : ℝ ↦ (σ * ‖c‖) * z) =
      gaussianReal 0 (NNReal.mk ((σ * ‖c‖) ^ 2) (sq_nonneg _)) := by
    rw [gaussianReal_map_const_mul]
    simp
  rw [hscale, ← hmapL]
  exact (hasLaw_map (P := multivariateGaussian 0 (σ ^ 2 • 1)) L.continuous.aemeasurable).comp hω

private lemma indepFun_inner_projOrth_of_hasLaw_multivariateGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    IndepFun (fun x ↦ ⟪c, ω x⟫_ℝ)
      (fun x ↦ ω x - (⟪c, ω x⟫_ℝ / ‖c‖ ^ 2) • c) P := by
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  let A : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ c j
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (if i = j then 1 else 0) - c i * c j / ‖c‖ ^ 2
  have hnorm_sq : ∑ k : Fin n, c k * c k = ‖c‖ ^ 2 := by
    simpa [sq] using (EuclideanSpace.real_norm_sq_eq c).symm
  have hnorm_ne : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hcross : A * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * B.transpose = 0 := by
    ext i j
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, A, B, Matrix.of_apply]
    have hsum : ∑ k : Fin n, c k * ((if j = k then 1 else 0) - c j * c k / ‖c‖ ^ 2) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      simp only [Fintype.sum_ite_eq]
      have hterm : ∑ k : Fin n, c k * (c j * c k / ‖c‖ ^ 2) =
          (c j / ‖c‖ ^ 2) * ∑ k : Fin n, c k * c k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hterm, hnorm_sq, div_mul_cancel₀ _ hnorm_ne, sub_self]
    calc
      ∑ k : Fin n, σ ^ 2 * c k * ((if j = k then 1 else 0) - c j * c k / ‖c‖ ^ 2)
          = σ ^ 2 * ∑ k : Fin n, c k * ((if j = k then 1 else 0) - c j * c k / ‖c‖ ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hsum, mul_zero]
  have hind := (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    hS hω A B).mpr hcross
  have hA : (fun x ↦ ⟪c, ω x⟫_ℝ) = (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
      (fun x ↦ A.toEuclideanLin (ω x)) := by
    ext x
    simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hB : (fun x ↦ ω x - (⟪c, ω x⟫_ℝ / ‖c‖ ^ 2) • c) =
      id ∘ (fun x ↦ B.toEuclideanLin (ω x)) := by
    ext x i
    simp only [Function.comp_apply, id_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    simp only [Fintype.sum_ite_eq]
    congr 1
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hA, hB]
  exact hind.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable measurable_id

/-- Bochner integrability of `x ↦ if b < ⟪c, ω x⟫_ℝ then ω x else 0` when `ω` has centered
isotropic multivariate Gaussian law. -/
theorem integrable_indicator_gt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (b : ℝ) :
    Integrable (fun x ↦ if b < ⟪c, ω x⟫_ℝ then ω x else 0) P := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ if b < ⟪c, z⟫_ℝ then z else 0
  have hf_meas : Measurable f :=
    measurable_id.ite (measurableSet_lt measurable_const (innerSL ℝ c).continuous.measurable)
      measurable_const
  have hf_int : Integrable f (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    refine IsGaussian.integrable_id.mono hf_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [f]
    split_ifs <;> simp
  exact hω.integrable_comp hf_int

/-- Bochner integrability of `x ↦ if ⟪c, ω x⟫_ℝ < b then ω x else 0` when `ω` has centered
isotropic multivariate Gaussian law. -/
theorem integrable_indicator_lt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (b : ℝ) :
    Integrable (fun x ↦ if ⟪c, ω x⟫_ℝ < b then ω x else 0) P := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ if ⟪c, z⟫_ℝ < b then z else 0
  have hf_meas : Measurable f :=
    measurable_id.ite (measurableSet_lt (innerSL ℝ c).continuous.measurable measurable_const)
      measurable_const
  have hf_int : Integrable f (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    refine IsGaussian.integrable_id.mono hf_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [f]
    split_ifs <;> simp
  exact hω.integrable_comp hf_int

/-- Upper Gaussian half-space first-moment identity: for `ω ∼ N(0, σ² I)` with `σ > 0` and
`c ≠ 0`, `∫ x, (if b < ⟪c, ω x⟫_ℝ then ω x else 0) ∂P = ((σ / ‖c‖) * φ (b / (σ * ‖c‖))) • c`. -/
theorem integral_indicator_gt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hσ : 0 < σ) (hc : c ≠ 0) (b : ℝ) :
    ∫ x, (if b < ⟪c, ω x⟫_ℝ then ω x else 0) ∂P =
      ((σ / ‖c‖) * gaussianPDFReal 0 1 (b / (σ * ‖c‖))) • c := by
  let T : Ω → ℝ := fun x ↦ ⟪c, ω x⟫_ℝ
  let R : Ω → EuclideanSpace ℝ (Fin n) := fun x ↦ ω x - (T x / ‖c‖ ^ 2) • c
  let ind : ℝ → ℝ := fun t ↦ if b < t then 1 else 0
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hc2_ne : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
  have hs_pos : 0 < σ * ‖c‖ := mul_pos hσ hc_pos
  have hω_int : Integrable ω P := hω.integrable_comp IsGaussian.integrable_id
  have hT_int : Integrable T P := (innerSL ℝ c).integrable_comp hω_int
  have hT_meas : AEMeasurable T P :=
    (innerSL ℝ c).continuous.measurable.comp_aemeasurable hω.aemeasurable
  have hind_meas : Measurable ind :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  have hT_gt_int : Integrable (fun x ↦ if b < T x then T x else 0) P := by
    refine hT_int.mono ((measurable_id.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const).comp_aemeasurable hT_meas |>.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    split_ifs <;> simp
  have hf1_int : Integrable (fun x ↦ ((if b < T x then T x else 0) / ‖c‖ ^ 2) • c) P :=
    (hT_gt_int.div_const _).smul_const c
  have hR_int : Integrable R P := hω_int.sub ((hT_int.div_const _).smul_const c)
  have hf2_int : Integrable (fun x ↦ ind (T x) • R x) P := by
    refine hR_int.mono ((hind_meas.comp_aemeasurable hT_meas).aestronglyMeasurable.smul
      hR_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hind_le : |ind (T x)| ≤ 1 := by
      dsimp only [ind]
      split_ifs <;> norm_num
    exact mul_le_of_le_one_left (norm_nonneg _) hind_le
  have hdecomp : (fun x ↦ if b < T x then ω x else 0) =
      fun x ↦ ((if b < T x then T x else 0) / ‖c‖ ^ 2) • c + ind (T x) • R x := by
    ext x
    by_cases hx : b < T x
    · simp only [hx, ↓reduceIte, ind, one_smul, R]
      abel_nf
    · simp [hx, ind]
  have hR_mean : ∫ x, R x ∂P = 0 := by
    have hω_mean : ∫ x, ω x ∂P = 0 :=
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hω
    have hT_mean : ∫ x, T x ∂P = 0 := by
      have hcomm := (innerSL ℝ c).integral_comp_comm hω_int
      simpa [T, hω_mean] using hcomm
    change ∫ x, (ω x - (T x / ‖c‖ ^ 2) • c) ∂P = 0
    rw [integral_sub hω_int ((hT_int.div_const _).smul_const c), integral_smul_const,
      integral_div, hT_mean, zero_div, zero_smul, hω_mean, sub_zero]
  have hindep : IndepFun (fun x ↦ ind (T x)) R P :=
    (indepFun_inner_projOrth_of_hasLaw_multivariateGaussian hc hω).comp hind_meas measurable_id
  have horth_int : ∫ x, ind (T x) • R x ∂P = 0 := by
    rw [hindep.integral_fun_smul_eq_smul_integral
      (hind_meas.comp_aemeasurable hT_meas).aestronglyMeasurable hR_int.aestronglyMeasurable,
      hR_mean, smul_zero]
  have hT_law := inner_hasLaw_gaussianReal_of_hasLaw_multivariateGaussian (c := c) hω
  have hT_gt_eval : ∫ x, (if b < T x then T x else 0) ∂P =
      (σ * ‖c‖) * gaussianPDFReal 0 1 (b / (σ * ‖c‖)) := by
    have hmeas_gt : AEStronglyMeasurable (fun t : ℝ ↦ if b < t then t else 0)
        ((gaussianReal 0 1).map (fun z : ℝ ↦ (σ * ‖c‖) * z)) :=
      (measurable_id.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const).aestronglyMeasurable
    rw [show (fun x ↦ if b < T x then T x else 0) =
        (fun t : ℝ ↦ if b < t then t else 0) ∘ (fun x ↦ ⟪c, ω x⟫_ℝ) from rfl,
      hT_law.integral_comp hmeas_gt, integral_map (by fun_prop) hmeas_gt]
    have hscale_gt : (fun z : ℝ ↦ if b < (σ * ‖c‖) * z then (σ * ‖c‖) * z else 0) =
        fun z ↦ (σ * ‖c‖) * (if b / (σ * ‖c‖) < z then z else 0) := by
      ext z
      have hlt : b < σ * ‖c‖ * z ↔ b / (σ * ‖c‖) < z := by
        rw [div_lt_iff₀' hs_pos]
      by_cases hz : b / (σ * ‖c‖) < z
      · simp [hz, hlt.mpr hz]
      · have hnot : ¬b < σ * ‖c‖ * z := fun h ↦ hz (hlt.mp h)
        simp [hz, hnot]
    rw [hscale_gt, integral_const_mul, integral_indicator_gt_gaussianReal]
  rw [hdecomp, integral_add hf1_int hf2_int, horth_int, add_zero, integral_smul_const,
    integral_div, hT_gt_eval]
  congr 1
  field_simp [hc_pos.ne']

/-- Lower Gaussian half-space first-moment identity: for `ω ∼ N(0, σ² I)` with `σ > 0` and
`c ≠ 0`, `∫ x, (if ⟪c, ω x⟫_ℝ < b then ω x else 0) ∂P = -(((σ / ‖c‖) * φ (b / (σ * ‖c‖))) • c)`. -/
theorem integral_indicator_lt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hσ : 0 < σ) (hc : c ≠ 0) (b : ℝ) :
    ∫ x, (if ⟪c, ω x⟫_ℝ < b then ω x else 0) ∂P =
      -(((σ / ‖c‖) * gaussianPDFReal 0 1 (b / (σ * ‖c‖))) • c) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hT_law := inner_hasLaw_gaussianReal_of_hasLaw_multivariateGaussian (c := c) hω
  have hv : NNReal.mk ((σ * ‖c‖) ^ 2) (sq_nonneg _) ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj, NNReal.coe_mk, NNReal.coe_zero]
    exact pow_ne_zero 2 (mul_pos hσ hc_pos).ne'
  have hnull_sing : NullSingletonClass
      (gaussianReal 0 (NNReal.mk ((σ * ‖c‖) ^ 2) (sq_nonneg _))) :=
    nullSingletonClass_gaussianReal hv
  have hP_eq_b : P {x | ⟪c, ω x⟫_ℝ = b} = 0 := by
    have hmap_eq : ((gaussianReal 0 1).map (fun z : ℝ ↦ (σ * ‖c‖) * z)) {b} = 0 := by
      rw [gaussianReal_map_const_mul]
      simp [measure_singleton]
    have hpre : P ((fun x ↦ ⟪c, ω x⟫_ℝ) ⁻¹' {b}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hT_law.aemeasurable (measurableSet_singleton b),
        hT_law.map_eq]
      exact hmap_eq
    simpa [Set.preimage, Set.mem_singleton_iff] using hpre
  have hae : (fun x ↦ (if b < ⟪c, ω x⟫_ℝ then ω x else 0) +
      (if ⟪c, ω x⟫_ℝ < b then ω x else 0)) =ᵐ[P] ω := by
    have hne : ∀ᵐ x ∂P, ⟪c, ω x⟫_ℝ ≠ b := ae_iff.mpr (by simpa [ne_eq] using hP_eq_b)
    filter_upwards [hne] with x hx
    rcases lt_trichotomy ⟪c, ω x⟫_ℝ b with hlt | heq | hgt
    · simp [hlt, hlt.not_gt]
    · exact (hx heq).elim
    · simp [hgt, hgt.not_gt]
  have hsum : (∫ x, (if b < ⟪c, ω x⟫_ℝ then ω x else 0) ∂P) +
      (∫ x, (if ⟪c, ω x⟫_ℝ < b then ω x else 0) ∂P) = 0 := by
    rw [← integral_add (integrable_indicator_gt_gaussian hω b)
      (integrable_indicator_lt_gaussian hω b), integral_congr_ae hae,
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hω]
  rw [integral_indicator_gt_gaussian hω hσ hc b] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- Inner-product projection of the upper Gaussian half-space first-moment identity:
`∫ x, (if b < ⟪c, ω x⟫_ℝ then ⟪v, ω x⟫_ℝ else 0) ∂P = ((σ / ‖c‖) * φ (b / (σ * ‖c‖))) * ⟪v, c⟫_ℝ`.
-/
theorem integral_inner_indicator_gt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hσ : 0 < σ) (hc : c ≠ 0) (b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, (if b < ⟪c, ω x⟫_ℝ then ⟪v, ω x⟫_ℝ else 0) ∂P =
      ((σ / ‖c‖) * gaussianPDFReal 0 1 (b / (σ * ‖c‖))) * ⟪v, c⟫_ℝ := by
  have hpt : (fun x ↦ if b < ⟪c, ω x⟫_ℝ then ⟪v, ω x⟫_ℝ else 0) =
      fun x ↦ innerSL ℝ v (if b < ⟪c, ω x⟫_ℝ then ω x else 0) := by
    ext x
    split_ifs <;> simp
  rw [hpt, (innerSL ℝ v).integral_comp_comm (integrable_indicator_gt_gaussian hω b),
    integral_indicator_gt_gaussian hω hσ hc b]
  simp

/-- Inner-product projection of the lower Gaussian half-space first-moment identity:
`∫ x, (if ⟪c, ω x⟫_ℝ < b then ⟪v, ω x⟫_ℝ else 0) ∂P`
`= -(((σ / ‖c‖) * φ (b / (σ * ‖c‖))) * ⟪v, c⟫_ℝ)`. -/
theorem integral_inner_indicator_lt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hσ : 0 < σ) (hc : c ≠ 0) (b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, (if ⟪c, ω x⟫_ℝ < b then ⟪v, ω x⟫_ℝ else 0) ∂P =
      -(((σ / ‖c‖) * gaussianPDFReal 0 1 (b / (σ * ‖c‖))) * ⟪v, c⟫_ℝ) := by
  have hpt : (fun x ↦ if ⟪c, ω x⟫_ℝ < b then ⟪v, ω x⟫_ℝ else 0) =
      fun x ↦ innerSL ℝ v (if ⟪c, ω x⟫_ℝ < b then ω x else 0) := by
    ext x
    split_ifs <;> simp
  rw [hpt, (innerSL ℝ v).integral_comp_comm (integrable_indicator_lt_gaussian hω b),
    integral_indicator_lt_gaussian hω hσ hc b]
  simp only [map_neg, map_smul, innerSL_apply_apply, smul_eq_mul]

/-- Coordinatewise projection of the upper Gaussian half-space first-moment identity:
`∫ x, (if b < ⟪c, ω x⟫_ℝ then ω x i else 0) ∂P = ((σ / ‖c‖) * φ (b / (σ * ‖c‖))) * c i`. -/
theorem integral_eval_indicator_gt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hσ : 0 < σ) (hc : c ≠ 0) (b : ℝ) (i : Fin n) :
    ∫ x, (if b < ⟪c, ω x⟫_ℝ then ω x i else 0) ∂P =
      ((σ / ‖c‖) * gaussianPDFReal 0 1 (b / (σ * ‖c‖))) * c i := by
  simpa [EuclideanSpace.inner_single_left] using
    integral_inner_indicator_gt_gaussian hω hσ hc b (EuclideanSpace.single i 1)

/-- Coordinatewise projection of the lower Gaussian half-space first-moment identity:
`∫ x, (if ⟪c, ω x⟫_ℝ < b then ω x i else 0) ∂P = -(((σ / ‖c‖) * φ (b / (σ * ‖c‖))) * c i)`. -/
theorem integral_eval_indicator_lt_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ω : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hσ : 0 < σ) (hc : c ≠ 0) (b : ℝ) (i : Fin n) :
    ∫ x, (if ⟪c, ω x⟫_ℝ < b then ω x i else 0) ∂P =
      -(((σ / ‖c‖) * gaussianPDFReal 0 1 (b / (σ * ‖c‖))) * c i) := by
  simpa [EuclideanSpace.inner_single_left] using
    integral_inner_indicator_lt_gaussian hω hσ hc b (EuclideanSpace.single i 1)

end GaussianHalfSpace

/-! ### 2. Gaussian Quadratic Form Mean and Variance -/

section GaussianQuadraticForm

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    z.ofLp ⬝ᵥ S *ᵥ z.ofLp = ⟪z, S.toEuclideanLin z⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma map_smul_stdGaussian_eq {d : ℕ} (σ : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ σ • g) =
      multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one 0 σ
  simpa [zero_add, smul_zero, multivariateGaussian_zero_one] using h

/-- Square-integrability of a quadratic form `(Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp` under
`Z ∼ N(0, σ² I)`. -/
theorem memLp_two_dotProduct_mulVec_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (fun x ↦ (Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp) 2 P := by
  have h_holder : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    rw [show (4 : ENNReal) = ((4 : ℝ≥0) : ENNReal) from rfl,
      show (2 : ENNReal) = ((2 : ℝ≥0) : ENNReal) from rfl,
      ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
    congr 1
    norm_num
  have hcoord (i : Fin d) : MemLp (fun x ↦ Z x i) 4 P := by
    simpa [Function.comp_def, EuclideanSpace.coe_proj] using
      hZ.memLp_comp (IsGaussian.memLp_dual (multivariateGaussian 0 (σ ^ 2 • 1))
        (EuclideanSpace.proj (𝕜 := ℝ) i) 4 (by simp))
  have hsum : (fun x ↦ (Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, S i j * (Z x i * Z x j) := by
    ext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
    ((hcoord i).mul (hcoord j)).const_mul _

/-- Expectation of a quadratic form of an isotropic centered Gaussian vector:
`∫ x, (Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp ∂P = σ ^ 2 * S.trace`. -/
theorem integral_dotProduct_mulVec_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, (Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp ∂P = σ ^ 2 * S.trace := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp ⬝ᵥ S *ᵥ z.ofLp) := by
    simp_rw [dotProduct_mulVec_eq_inner_toEuclideanLin]
    fun_prop
  rw [show (fun x ↦ (Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp) =
      (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp ⬝ᵥ S *ᵥ z.ofLp) ∘ Z from rfl,
    hZ.integral_comp hcont.aestronglyMeasurable, ← map_smul_stdGaussian_eq σ,
    integral_map (by fun_prop) hcont.aestronglyMeasurable]
  have hscale : (fun g : EuclideanSpace ℝ (Fin d) ↦ (σ • g).ofLp ⬝ᵥ S *ᵥ (σ • g).ofLp) =
      fun g ↦ σ ^ 2 * ⟪g, S.toEuclideanLin g⟫_ℝ := by
    ext g
    rw [dotProduct_mulVec_eq_inner_toEuclideanLin]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hscale, integral_const_mul, integral_quadraticForm_stdGaussian S]

/-- Variance of a symmetric quadratic form of an isotropic centered Gaussian vector:
`Var[fun x ↦ (Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp; P] = 2 * σ ^ 4 * ∑ i, ∑ j, S i j ^ 2`. -/
theorem variance_dotProduct_mulVec_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    Var[fun x ↦ (Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp; P] =
      2 * σ ^ 4 * ∑ i : Fin d, ∑ j : Fin d, S i j ^ 2 := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ z.ofLp ⬝ᵥ S *ᵥ z.ofLp
  have hq_cont : Continuous q := by
    dsimp only [q]
    simp_rw [dotProduct_mulVec_eq_inner_toEuclideanLin]
    fun_prop
  have hZ_var : Var[fun x ↦ (Z x).ofLp ⬝ᵥ S *ᵥ (Z x).ofLp; P] =
      Var[q; multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))] := by
    simpa [q, Function.comp_def] using
      (variance_map (X := q) (Y := Z) hq_cont.aemeasurable hZ.aemeasurable).symm.trans
        (by rw [hZ.map_eq])
  have hscale : (fun g : EuclideanSpace ℝ (Fin d) ↦ q (σ • g)) =
      fun g ↦ σ ^ 2 * ⟪g, S.toEuclideanLin g⟫_ℝ := by
    ext g
    dsimp only [q]
    rw [dotProduct_mulVec_eq_inner_toEuclideanLin]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hmap_var : Var[q; multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))] =
      Var[fun g : EuclideanSpace ℝ (Fin d) ↦ σ ^ 2 * ⟪g, S.toEuclideanLin g⟫_ℝ;
        stdGaussian (EuclideanSpace ℝ (Fin d))] := by
    rw [← map_smul_stdGaussian_eq σ,
      variance_map (X := q) (Y := fun g : EuclideanSpace ℝ (Fin d) ↦ σ • g)
        hq_cont.aemeasurable (by fun_prop)]
    simp [Function.comp_def, hscale]
  have htr : (S * S).trace = ∑ i : Fin d, ∑ j : Fin d, S i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS.apply j i, sq]
  rw [hZ_var, hmap_var, variance_const_mul,
    variance_quadraticForm_stdGaussian (Matrix.isHermitian_iff_isSymm.mpr hS), htr]
  ring

end GaussianQuadraticForm

/-! ### 3. Exponential Jensen Equality and Quadratic-Form Determination -/

section JensenAndCharFun

/-- Equality in Jensen's inequality for the strictly convex function `t ↦ exp (-t)` implies
almost-sure constancy of the integrable real random variable `X`. -/
theorem ae_eq_const_of_integral_exp_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hexp : Integrable (fun x ↦ Real.exp (-X x)) P)
    (heq : ∫ x, Real.exp (-X x) ∂P = Real.exp (-(∫ x, X x ∂P))) :
    X =ᵐ[P] fun _ ↦ ∫ y, X y ∂P := by
  have hstrict : StrictConvexOn ℝ univ (fun t : ℝ ↦ Real.exp (-t)) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simpa [smul_neg, neg_add_rev, add_comm] using
      strictConvexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) (neg_injective.ne hxy) ha hb hab
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) univ :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hdisj := hstrict.ae_eq_const_or_map_average_lt hcont isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hX hexp
  simp only [average_eq_integral] at hdisj
  rcases hdisj with hconst | hlt
  · exact hconst
  · exact absurd heq (ne_of_gt hlt)

/-- A symmetric random matrix `G : Ω → Matrix (Fin N) (Fin N) ℝ` whose quadratic forms match
those of a deterministic symmetric matrix `E` almost surely for each test vector `t` is almost
surely equal to `E`. -/
theorem isSymm_ae_eq_of_quadForm_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {G : Ω → Matrix (Fin N) (Fin N) ℝ} (hG : ∀ x, (G x).IsSymm)
    {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsSymm)
    (hquad : ∀ t : Fin N → ℝ, ∀ᵐ x ∂P, t ⬝ᵥ G x *ᵥ t = t ⬝ᵥ E *ᵥ t) :
    ∀ᵐ x ∂P, G x = E := by
  have hdiag : ∀ᵐ x ∂P, ∀ i : Fin N, G x i i = E i i := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hquad (Pi.single i 1)] with x hx
    simpa [single_dotProduct, Matrix.mulVec_single_one] using hx
  have hsum : ∀ᵐ x ∂P, ∀ i j : Fin N,
      (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ G x *ᵥ (Pi.single i 1 + Pi.single j 1) =
        (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ E *ᵥ (Pi.single i 1 + Pi.single j 1) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact hquad (Pi.single i 1 + Pi.single j 1)
  have hpolar (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsSymm) (i j : Fin N) :
      (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 + Pi.single j 1) =
        A i i + 2 * A i j + A j j := by
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct,
      Matrix.mulVec_single_one, one_mul, Matrix.col_apply, hA.apply j i]
    ring
  filter_upwards [hdiag, hsum] with x hxd hxs
  ext i j
  have hij := hxs i j
  rw [hpolar (G x) (hG x) i j, hpolar E hE i j, hxd i, hxd j] at hij
  linarith

/-- Explicit characteristic function of a centered multivariate Gaussian measure
`multivariateGaussian 0 S` with positive-semidefinite covariance `S`. -/
theorem charFun_multivariateGaussian_zero_apply {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef) (t : EuclideanSpace ℝ (Fin N)) :
    ∫ x, Complex.exp (Complex.I * ⟪t, x⟫_ℝ) ∂(multivariateGaussian 0 S) =
      Complex.exp (-(t.ofLp ⬝ᵥ S *ᵥ t.ofLp) / 2) := by
  have hcf := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin N))) hS t
  rw [charFun_apply] at hcf
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub] at hcf
  convert hcf using 2
  · ext x
    rw [real_inner_comm, mul_comm]
  · push_cast
    ring

end JensenAndCharFun

end Papers.arxiv_2608_08089
