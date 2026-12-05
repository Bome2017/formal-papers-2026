module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import PaperLib.Probability.Concentration.MatrixBernstein.VectorDilation
public import Papers.arxiv_2609_16497.Contamination

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Moment Concentration and Truncation Bounds for Finite-Sample Inference

This module formalizes the rate constant `thm66RateConst`, chi-squared truncation factor bounds
(`truncFactor_pos_of_pos`, `truncFactor_le_one`, `truncFactor_le_sq`, `truncFactor_le_self`),
and Appendix B Steps 1–2 concentration inequalities (`step1_secondMoment_concentration`,
`step2_mass_concentration`, `step2_meanShift_concentration`) of Lubukayi and Ntolo
(`arXiv:2609.16497v1`).

## Source correspondence

- Section 2.2 (`main.tex:157-164`): `truncFactor_pos_of_pos`, `truncFactor_le_one`,
  `truncFactor_le_sq`, `truncFactor_le_self`.
- Appendix B, Step 1 (`main.tex:706-710`): `step1_secondMoment_concentration`.
- Appendix B, Step 2 (`main.tex:712-722`): `step2_mass_concentration`,
  `step2_meanShift_concentration`.
- Appendix B, Step 3 (`main.tex:748-752`): `thm66RateConst`, `thm66RateConst_pos`.

## Formalization Notes

- Appendix B, Step 2 (`main.tex:718-721`) bounds `‖w_j u_j‖ ≤ τ * σ` and applies symmetric
  dilation directly to the centered summands `w_j u_j - E[w_j u_j]`, whose norm bound is
  `2 * τ * σ`; the sub-Gaussian regime in `step2_meanShift_concentration` holds for
  `s ≤ (1 / 2) * τ * σ * WBar`, which suffices unconditionally in Step 3 since
  `C_d(τ) ≤ min 1 (τ ^ 2) ≤ τ` gives `α ≤ (1 / 4) * τ`.
- Appendix B, Step 3 (`main.tex:748-752`) writes `c_r = (3 / 8) * (C_d(τ) / C_1)^2` without
  dividing by `max 1 (τ ^ 4)` for `τ > 1`; `thm66RateConst d τ` includes `max 1 (τ ^ 4)` in the
  denominator so the bound holds for all `τ > 0` (matching `(3 / 8) * (C_d(τ) / C_1)^2`
  whenever `τ ≤ 1`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16497

/-! ### 1. Rate Constant and Truncation Factor Bounds -/

section RateConst

/-- Dimension- and truncation-dependent rate constant `c_r(d, τ)` governing the exponential
concentration rate in Theorem 6.6. -/
def thm66RateConst (d : ℕ) (τ : ℝ) : ℝ :=
  (3 / (8 * max 1 (τ ^ 4))) * (truncFactor d τ / (2 * (1 + τ) * (1 + 3 * τ))) ^ 2

/-- Definitional unfolding of `thm66RateConst`. -/
lemma thm66RateConst_def (d : ℕ) (τ : ℝ) :
    thm66RateConst d τ =
      (3 / (8 * max 1 (τ ^ 4))) * (truncFactor d τ / (2 * (1 + τ) * (1 + 3 * τ))) ^ 2 := by
  unfold thm66RateConst; rfl

private lemma truncFactor_eq_regularizedGamma_div {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) :
    truncFactor d τ =
      TauCeti.regularizedGamma (((d : ℝ) + 2) / 2) ((1 / 2) * τ ^ 2) /
        TauCeti.regularizedGamma ((d : ℝ) / 2) ((1 / 2) * τ ^ 2) := by
  rw [truncFactor_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd2_pos,
    TauCeti.Probability.measureReal_Iic_gammaMeasure (by positivity) (by norm_num) (τ ^ 2),
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_pos,
    TauCeti.Probability.measureReal_Iic_gammaMeasure (by positivity) (by norm_num) (τ ^ 2)]

/-- Strict positivity of the chi-squared truncation factor `C_d(τ)` for `1 ≤ d` and `0 < τ`. -/
lemma truncFactor_pos_of_pos {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    0 < truncFactor d τ := by
  rw [truncFactor_eq_regularizedGamma_div hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact div_pos (TauCeti.regularizedGamma_pos (by positivity) (by positivity))
    (TauCeti.regularizedGamma_pos (by positivity) (by positivity))

/-- Upper bound `C_d(τ) ≤ 1` on the chi-squared truncation factor for `1 ≤ d` and `0 < τ`. -/
lemma truncFactor_le_one {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    truncFactor d τ ≤ 1 := by
  rw [truncFactor_eq_regularizedGamma_div hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hs_pos : 0 < (d : ℝ) / 2 := by positivity
  have hx_pos : 0 < (1 / 2) * τ ^ 2 := by positivity
  rw [div_le_one (TauCeti.regularizedGamma_pos hs_pos hx_pos),
    show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring,
    TauCeti.regularizedGamma_add_one hs_pos hx_pos.le]
  have hg : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hrem : 0 ≤ ((1 / 2) * τ ^ 2) ^ ((d : ℝ) / 2) * Real.exp (-((1 / 2) * τ ^ 2)) /
      Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  linarith

/-- Quadratic upper bound `C_d(τ) ≤ τ ^ 2` on the chi-squared truncation factor for `1 ≤ d`
and `0 < τ`. -/
lemma truncFactor_le_sq {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    truncFactor d τ ≤ τ ^ 2 := by
  rw [truncFactor_eq_regularizedGamma_div hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set s := (d : ℝ) / 2; set x := (1 / 2) * τ ^ 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hx_pos : 0 < x := by dsimp [x]; positivity
  rw [div_le_iff₀ (TauCeti.regularizedGamma_pos hs_pos hx_pos),
    show ((d : ℝ) + 2) / 2 = s + 1 by dsimp [s]; ring,
    TauCeti.regularizedGamma_eq_div, TauCeti.regularizedGamma_eq_div,
    TauCeti.lowerIncompleteGamma_eq_integral hx_pos.le,
    TauCeti.lowerIncompleteGamma_eq_integral hx_pos.le]
  have hint_le : ∫ t in (0 : ℝ)..x, t ^ (s + 1 - 1) * Real.exp (-t) ≤
      x * ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx_pos.le
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x)
      ((TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x).const_mul x)
      fun t ht ↦ ?_
    have hpow_eq : t ^ (s + 1 - 1) = t * t ^ (s - 1) := by
      rw [show s + 1 - 1 = (s - 1) + 1 by ring]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [Real.zero_rpow (by linarith : (s - 1) + 1 ≠ 0), zero_mul]
      · rw [Real.rpow_add ht_pos, Real.rpow_one, mul_comm]
    rw [hpow_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.2
      (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_nonneg _))
  have hgs_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  rw [Real.Gamma_add_one hs_pos.ne', div_le_iff₀ (mul_pos hs_pos hgs_pos)]
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t) := by
    rw [← TauCeti.lowerIncompleteGamma_eq_integral hx_pos.le]
    exact TauCeti.lowerIncompleteGamma_nonneg s x
  have hdiv_gs : (∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t)) / Real.Gamma s *
      (s * Real.Gamma s) = s * ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t) := by
    field_simp [hgs_pos.ne']
  rw [mul_assoc, hdiv_gs, ← mul_assoc]
  have hx_le : x ≤ τ ^ 2 * s := by
    dsimp [x, s]; have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [sq_nonneg τ]
  exact hint_le.trans (mul_le_mul_of_nonneg_right hx_le hint_nn)

/-- Linear upper bound `C_d(τ) ≤ τ` on the chi-squared truncation factor for `1 ≤ d`
and `0 < τ`. -/
lemma truncFactor_le_self {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    truncFactor d τ ≤ τ := by
  rcases le_or_gt τ 1 with hle | hgt
  · exact (truncFactor_le_sq hd hτ).trans (by nlinarith)
  · exact (truncFactor_le_one hd hτ).trans hgt.le

/-- Positivity of `thm66RateConst d τ` for `1 ≤ d` and `0 < τ`. -/
lemma thm66RateConst_pos {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    0 < thm66RateConst d τ := by
  rw [thm66RateConst_def]
  have hC := truncFactor_pos_of_pos hd hτ
  have hmax : (0 : ℝ) < max 1 (τ ^ 4) := lt_max_of_lt_left zero_lt_one
  positivity

end RateConst

/-! ### 2. Matrix Bernstein Exponent and Single-Sample Moment Helpers -/

section Helpers

private lemma bernstein_exp_le_of_bdd {V_norm σ_sq M t : ℝ}
    (hV0 : 0 ≤ V_norm) (hV_le : V_norm ≤ σ_sq) (hM : 0 < M) (ht : 0 ≤ t)
    (hσ : 0 < σ_sq) (hMt : M * t ≤ σ_sq) :
    Real.exp (-(t ^ 2 / 2) / (V_norm + M * t / 3)) ≤ Real.exp (-(3 * t ^ 2) / (8 * σ_sq)) := by
  apply Real.exp_le_exp.mpr
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hden_pos : 0 < V_norm + M * t / 3 := by positivity
    have hden_le : V_norm + M * t / 3 ≤ (4 / 3) * σ_sq := by linarith
    have hfrac : (3 * t ^ 2) / (8 * σ_sq) ≤ (t ^ 2 / 2) / (V_norm + M * t / 3) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith [sq_nonneg t]
    rw [neg_div, neg_div]; exact neg_le_neg hfrac

/-- Measurability of the single-point truncated Gaussian weight `y ↦ empWeight σ τ x y`. -/
lemma measurable_empWeight {d : ℕ} (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (empWeight σ τ x) := by
  have hfun : empWeight σ τ x = fun y ↦ Set.indicator {u : EuclideanSpace ℝ (Fin d) | ‖u‖ ≤ τ * σ}
      (fun u ↦ Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2))) (y - x) := by
    ext y; simp [empWeight_def, truncatedGaussianKernel_def, Set.indicator_apply,
      gaussianKernel_def]
  rw [hfun]
  exact (((by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
    Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2))).measurable).indicator
    (isClosed_le continuous_norm continuous_const).measurableSet).comp
    (measurable_id.sub measurable_const)

/-- Non-negativity of the empirical truncated Gaussian weight `empWeight σ τ x y`. -/
lemma empWeight_nonneg {d : ℕ} (σ τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ empWeight σ τ x y :=
  empWeight_def σ τ x y ▸ truncatedGaussianKernel_nonneg σ τ (y - x)

private lemma empWeight_le_one {d : ℕ} (σ τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    empWeight σ τ x y ≤ 1 :=
  empWeight_def σ τ x y ▸ truncatedGaussianKernel_le_one σ τ (y - x)

/-- Integrability of `ω ↦ empWeight σ τ x (Y ω)` on a probability space for any measurable
sample `Y`. -/
lemma integrable_empWeight {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : AEMeasurable Y μ) (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ empWeight σ τ x (Y ω)) μ :=
  Integrable.of_bound ((measurable_empWeight σ τ x).comp_aemeasurable hY).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (empWeight_nonneg σ τ x (Y ω))]; exact empWeight_le_one σ τ x (Y ω))

/-- Norm bound `‖empWeight σ τ x y • (y - x)‖ ≤ τ * σ` for `0 < σ` and `0 < τ`. -/
lemma norm_empWeight_smul_sub_le {d : ℕ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖empWeight σ τ x y • (y - x)‖ ≤ τ * σ := by
  rw [norm_smul, Real.norm_of_nonneg (empWeight_nonneg σ τ x y), empWeight_def,
    truncatedGaussianKernel_def]
  split_ifs with hle
  · exact (mul_le_of_le_one_left (norm_nonneg _) (gaussianKernel_le_one σ (y - x))).trans hle
  · simp [mul_nonneg hτ.le hσ.le]

private lemma empWeight_mul_norm_sq_le {d : ℕ} (σ τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    empWeight σ τ x y * ‖y - x‖ ^ 2 ≤ τ ^ 2 * σ ^ 2 * empWeight σ τ x y := by
  rw [empWeight_def, truncatedGaussianKernel_def]
  split_ifs with hle
  · have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [gaussianKernel_pos σ (y - x), show (τ * σ) ^ 2 = τ ^ 2 * σ ^ 2 by ring]
  · simp

private lemma norm_empWeight_smul_sub_sq_le {d : ℕ} (σ τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖empWeight σ τ x y • (y - x)‖ ^ 2 ≤ τ ^ 2 * σ ^ 2 * empWeight σ τ x y := by
  rw [norm_smul, Real.norm_of_nonneg (empWeight_nonneg σ τ x y), mul_pow]
  have := empWeight_nonneg σ τ x y; have := empWeight_le_one σ τ x y
  exact (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)).trans
    (empWeight_mul_norm_sq_le σ τ x y)

private lemma quadForm_rankOne {d : ℕ} (w : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    star v ⬝ᵥ (Matrix.of fun a c : Fin d ↦ w * (y a - x a) * (y c - x c)) *ᵥ v =
      w * (∑ a : Fin d, v a * (y a - x a)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
  rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma rankOne_empSecondMoment_props {d : ℕ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    let A := Matrix.of fun a c : Fin d ↦ empWeight σ τ x y * (y a - x a) * (y c - x c)
    let R := τ ^ 2 * σ ^ 2
    A.IsSymm ∧ A.PosSemidef ∧ A ≤ (R * empWeight σ τ x y) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      A ^ 2 ≤ R • A := by
  intro A R
  have hw0 := empWeight_nonneg σ τ x y; have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hsymm : A.IsSymm := by ext a c; simp only [A, Matrix.transpose_apply, Matrix.of_apply]; ring
  have hA_psd : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
    rw [quadForm_rankOne]; exact mul_nonneg hw0 (sq_nonneg _)
  have hy_norm : ‖y - x‖ ^ 2 = ∑ a : Fin d, (y a - x a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hA_le : A ≤ (R * empWeight σ τ x y) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul _).sub hsymm)) fun v ↦ ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul, quadForm_rankOne]
    have hcs : (∑ a : Fin d, v a * (y a - x a)) ^ 2 ≤ (star v ⬝ᵥ v) * ‖y - x‖ ^ 2 := by
      rw [show star v ⬝ᵥ v = ∑ a : Fin d, v a ^ 2 by simp [dotProduct, sq], hy_norm]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ v a) (fun a ↦ y a - x a)
    have hv_dot_nn : 0 ≤ star v ⬝ᵥ v := by
      simp only [dotProduct, star_trivial]; exact Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
    have hw_nsq := empWeight_mul_norm_sq_le σ τ x y; nlinarith
  have hA_sq : A ^ 2 ≤ R • A := by
    have hsq_eq : A ^ 2 = (empWeight σ τ x y * ‖y - x‖ ^ 2) • A := by
      ext a c; rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hy_norm]
      simp only [A, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsq_eq, ← sub_nonneg, Matrix.nonneg_iff_posSemidef, ← sub_smul]
    exact hA_psd.smul (sub_nonneg.mpr ((empWeight_mul_norm_sq_le σ τ x y).trans
      (mul_le_of_le_one_right hR0 (empWeight_le_one σ τ x y))))
  exact ⟨hsymm, hA_psd, hA_le, hA_sq⟩

/-- Loewner monotonicity of the L2 operator norm for positive semidefinite real matrices. -/
lemma posSemidef_norm_le_of_le {d : ℕ} [Nonempty (Fin d)]
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  rw [← hA.lambdaMax_eq_norm, ← hB.lambdaMax_eq_norm,
    hA.isHermitian.isSymm.lambdaMax_le_iff_le_smul_one]
  exact hAB.trans ((hB.isHermitian.isSymm.lambdaMax_le_iff_le_smul_one _).mp le_rfl)

private lemma opNorm_smul_one_le {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ‖c • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ c := by
  rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_of_le_one_right hc Matrix.l2_opNorm_one_le

/-- Operator norm bound `‖u v^T‖ ≤ ‖u‖ * ‖v‖` for the outer product of two Euclidean vectors. -/
lemma outerProd_norm_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.of (fun a c : Fin d ↦ u a * v c)‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hvec : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (Matrix.of (fun a c : Fin d ↦ u a * v c)) x = (inner ℝ v x) • u := by
    ext a
    simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, PiLp.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hvec, norm_smul, Real.norm_eq_abs]
  calc |inner ℝ v x| * ‖u‖
    _ ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

end Helpers

/-! ### 3. Matrix Bernstein Concentration for Empirical Moments (Appendix B, Steps 1–2) -/

section MomentsConcentration

private def matrixTransposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }

private def matrixQuadFormCLM {d : ℕ} (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star v ⬝ᵥ A *ᵥ v
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private lemma integral_isSymm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Matrix (Fin d) (Fin d) ℝ} (hF_int : Integrable F μ)
    (hF_symm : ∀ ω, (F ω).IsSymm) : (∫ ω, F ω ∂μ).IsSymm := by
  have h := ((matrixTransposeCLM d).integral_comp_comm hF_int).symm
  change (∫ ω, F ω ∂μ)ᵀ = ∫ ω, (F ω)ᵀ ∂μ at h; change (∫ ω, F ω ∂μ)ᵀ = ∫ ω, F ω ∂μ
  rw [h]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hF_symm ω).eq)

private lemma integral_posSemidef {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Matrix (Fin d) (Fin d) ℝ} (hF_int : Integrable F μ)
    (hF_symm : ∀ ω, (F ω).IsSymm) (hF_psd : ∀ ω, (F ω).PosSemidef) :
    (∫ ω, F ω ∂μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (integral_isSymm hF_int hF_symm)) fun v ↦ ?_
  change 0 ≤ matrixQuadFormCLM v (∫ ω, F ω ∂μ)
  rw [← (matrixQuadFormCLM v).integral_comp_comm hF_int]
  exact integral_nonneg fun ω ↦ (hF_psd ω).re_dotProduct_nonneg v

private lemma measurable_empSecondMoment_single {d : ℕ} (σ τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      Matrix.of fun a c : Fin d ↦ empWeight σ τ x y * (y a - x a) * (y c - x c) := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦ ?_
  have hc (idx : Fin d) : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y idx - x idx) :=
    ((EuclideanSpace.proj idx).continuous.measurable).sub measurable_const
  exact ((measurable_empWeight σ τ x).mul (hc a)).mul (hc c)

/-- Symmetry, positive semidefiniteness, and Loewner upper bound for the single-sample expected
truncated second-moment matrix. -/
lemma expected_empSecondMoment_term_props {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : AEMeasurable Y μ)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    let B := ∫ ω, empSecondMoment ({()} : Finset Unit) (fun _ ↦ Y ω) σ τ x ∂μ
    B.IsSymm ∧ B.PosSemidef ∧
      B ≤ (τ ^ 2 * σ ^ 2 * ∫ ω, empWeight σ τ x (Y ω) ∂μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro B
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set R : ℝ := τ ^ 2 * σ ^ 2; have hR0 : 0 ≤ R := by dsimp [R]; positivity
  let f₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    Matrix.of fun a c : Fin d ↦ empWeight σ τ x y * (y a - x a) * (y c - x c)
  have hB_eq : B = ∫ ω, f₀ (Y ω) ∂μ := by
    dsimp [B]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      ext a c; simp [empSecondMoment_apply, f₀])
  have hf₀_meas : AEMeasurable (fun ω ↦ f₀ (Y ω)) μ :=
    (measurable_empSecondMoment_single σ τ x).comp_aemeasurable hY_meas
  have hf₀_norm (ω : Ω) : ‖f₀ (Y ω)‖ ≤ R := by
    have hp := rankOne_empSecondMoment_props hσ hτ x (Y ω)
    rw [hp.1.norm_le_iff_lambdaMax_le, hp.1.lambdaMax_le_iff_le_smul_one,
      hp.1.neg.lambdaMax_le_iff_le_smul_one]
    refine ⟨hp.2.2.1.trans ?_, (neg_nonpos.mpr (Matrix.nonneg_iff_posSemidef.mpr hp.2.1)).trans
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hR0))⟩
    rw [← sub_nonneg, ← sub_smul, ← mul_one_sub]
    exact Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosSemidef.one.smul (mul_nonneg hR0 (sub_nonneg.mpr (empWeight_le_one _ _ _ _))))
  have hf₀_int : Integrable (fun ω ↦ f₀ (Y ω)) μ :=
    Integrable.of_bound hf₀_meas.aestronglyMeasurable R (Filter.Eventually.of_forall hf₀_norm)
  have hw_int := integrable_empWeight hY_meas σ τ x
  have hsymm : B.IsSymm := hB_eq ▸ integral_isSymm hf₀_int
    fun ω ↦ (rankOne_empSecondMoment_props hσ hτ x (Y ω)).1
  have hpsd : B.PosSemidef := hB_eq ▸ integral_posSemidef hf₀_int
    (fun ω ↦ (rankOne_empSecondMoment_props hσ hτ x (Y ω)).1)
    (fun ω ↦ (rankOne_empSecondMoment_props hσ hτ x (Y ω)).2.1)
  have hle : B ≤ (R * ∫ ω, empWeight σ τ x (Y ω) ∂μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hB_eq, ← sub_nonneg, Matrix.nonneg_iff_posSemidef]
    have h1_int : Integrable (fun ω ↦
        (R * empWeight σ τ x (Y ω)) • (1 : Matrix (Fin d) (Fin d) ℝ)) μ :=
      (hw_int.const_mul R).smul_const _
    rw [show (R * ∫ ω, empWeight σ τ x (Y ω) ∂μ) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        ∫ ω, f₀ (Y ω) ∂μ =
        ∫ ω, ((R * empWeight σ τ x (Y ω)) • (1 : Matrix (Fin d) (Fin d) ℝ) - f₀ (Y ω)) ∂μ by
      rw [integral_sub h1_int hf₀_int, integral_smul_const, integral_const_mul]]
    exact integral_posSemidef (h1_int.sub hf₀_int)
      (fun ω ↦ (Matrix.isSymm_one.smul _).sub (rankOne_empSecondMoment_props hσ hτ x (Y ω)).1)
      (fun ω ↦ Matrix.nonneg_iff_posSemidef.mp
        (sub_nonneg.mpr (rankOne_empSecondMoment_props hσ hτ x (Y ω)).2.2.1))
  exact ⟨hsymm, hpsd, hle⟩

/-- **Appendix B, Step 1**: Matrix Bernstein concentration bound for the truncated empirical
second-moment matrix `Q` around its expectation `QBar`. -/
theorem step1_secondMoment_concentration {d n : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ind : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ j, AEMeasurable (X j) μ)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht_pos : 0 < t)
    (ht_le : t ≤ (τ ^ 2 * σ ^ 2) *
      ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) ∂μ) :
    let Q : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
      empSecondMoment Finset.univ (fun j ↦ X j ω) σ τ x
    let QBar : Matrix (Fin d) (Fin d) ℝ :=
      ∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) σ τ x ∂μ
    let WBar : ℝ := ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) ∂μ
    let R : ℝ := τ ^ 2 * σ ^ 2
    μ.real {ω | t ≤ ‖Q ω - QBar‖} ≤
      2 * (d : ℝ) * Real.exp (-(3 * t ^ 2) / (8 * R ^ 2 * WBar)) := by
  intro Q QBar WBar R
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let f₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    Matrix.of fun a c : Fin d ↦ empWeight σ τ x y * (y a - x a) * (y c - x c)
  have hf₀_meas : Measurable f₀ := measurable_empSecondMoment_single σ τ x
  let Z₀ : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ := fun j ω ↦ f₀ (X j ω)
  let B₀ : Fin n → Matrix (Fin d) (Fin d) ℝ := fun j ↦ ∫ ω, Z₀ j ω ∂μ
  let Z : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ := fun j ω ↦ Z₀ j ω - B₀ j
  have hZ₀_eq (j : Fin n) (ω : Ω) : empSecondMoment {j} (fun k ↦ X k ω) σ τ x = Z₀ j ω := by
    ext a c; simp [empSecondMoment_apply, Z₀, f₀]
  have hB₀_eq_unit (j : Fin n) :
      B₀ j = ∫ ω, empSecondMoment ({()} : Finset Unit) (fun _ ↦ X j ω) σ τ x ∂μ := by
    dsimp [B₀]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      ext a c; simp [empSecondMoment_apply, Z₀, f₀])
  have hsum_eq (ω : Ω) : Q ω - QBar = ∑ j : Fin n, Z j ω := by
    have hQ_eq : Q ω = ∑ j : Fin n, Z₀ j ω := by
      ext a c; simp [Q, empSecondMoment_apply, Z₀, f₀, Matrix.sum_apply]
    have hQBar_eq : QBar = ∑ j : Fin n, B₀ j :=
      Finset.sum_congr rfl fun j _ ↦ by simp_rw [hZ₀_eq]; rfl
    rw [hQ_eq, hQBar_eq, ← Finset.sum_sub_distrib]
  have hZ₀_props (j : Fin n) (ω : Ω) := rankOne_empSecondMoment_props hσ hτ x (X j ω)
  have hZ₀_le_R1 (j : Fin n) (ω : Ω) : Z₀ j ω ≤ R • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    (hZ₀_props j ω).2.2.1.trans <| by
      rw [← sub_nonneg, ← sub_smul, Matrix.nonneg_iff_posSemidef, ← mul_one_sub]
      exact Matrix.PosSemidef.one.smul
        (mul_nonneg hR_pos.le (sub_nonneg.mpr (empWeight_le_one _ _ _ _)))
  have hZ₀_norm (j : Fin n) (ω : Ω) : ‖Z₀ j ω‖ ≤ R := by
    have hsymm := (hZ₀_props j ω).1
    rw [hsymm.norm_le_iff_lambdaMax_le, hsymm.lambdaMax_le_iff_le_smul_one,
      hsymm.neg.lambdaMax_le_iff_le_smul_one]
    exact ⟨hZ₀_le_R1 j ω,
      (neg_nonpos.mpr (Matrix.nonneg_iff_posSemidef.mpr (hZ₀_props j ω).2.1)).trans
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hR_pos.le))⟩
  have hZ₀_meas (j : Fin n) : AEMeasurable (Z₀ j) μ := hf₀_meas.comp_aemeasurable (hX_meas j)
  have hZ₀_int (j : Fin n) : Integrable (Z₀ j) μ :=
    Integrable.of_bound (hZ₀_meas j).aestronglyMeasurable R
      (Filter.Eventually.of_forall (hZ₀_norm j))
  have hw_int (j : Fin n) := integrable_empWeight (hX_meas j) σ τ x
  have hB₀_props (j : Fin n) : (B₀ j).IsSymm ∧ (B₀ j).PosSemidef ∧
      B₀ j ≤ (R * ∫ ω, empWeight σ τ x (X j ω) ∂μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hB₀_eq_unit j]; exact expected_empSecondMoment_term_props hd (hX_meas j) hσ hτ x
  have hB₀_le_R1 (j : Fin n) : B₀ j ≤ R • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine (hB₀_props j).2.2.trans ?_; rw [← sub_nonneg, ← sub_smul]
    have hw_int_le : ∫ ω, empWeight σ τ x (X j ω) ∂μ ≤ 1 :=
      (integral_mono (hw_int j)
        (integrable_const 1) fun ω ↦ empWeight_le_one _ _ _ _).trans (by simp)
    exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (by nlinarith))
  have hZ_ind : ProbabilityTheory.iIndepFun Z μ :=
    hX_ind.comp (fun j y ↦ f₀ y - B₀ j) (fun j ↦ hf₀_meas.sub measurable_const)
  have hZ_meas (j : Fin n) : AEMeasurable (Z j) μ := (hZ₀_meas j).sub aemeasurable_const
  have hZ_symm (j : Fin n) (_ : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, (Z j ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ (hZ₀_props j ω).1.sub (hB₀_props j).1
  have hZ_mean (j : Fin n) (_ : j ∈ Finset.univ) : ∫ ω, Z j ω ∂μ = 0 := by
    dsimp [Z]; rw [integral_sub (hZ₀_int j) (integrable_const (B₀ j)), integral_const]; simp [B₀]
  have hZ_bdd (j : Fin n) (_ : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ R := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hsymm : (Z j ω).IsSymm := (hZ₀_props j ω).1.sub (hB₀_props j).1
    rw [hsymm.norm_le_iff_lambdaMax_le, hsymm.lambdaMax_le_iff_le_smul_one,
      hsymm.neg.lambdaMax_le_iff_le_smul_one]
    have hB0_nn : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ j :=
      Matrix.nonneg_iff_posSemidef.mpr (hB₀_props j).2.1
    have hZ0_nn : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₀ j ω :=
      Matrix.nonneg_iff_posSemidef.mpr (hZ₀_props j ω).2.1
    refine ⟨(sub_le_sub_left hB0_nn _).trans_eq (sub_zero _) |>.trans (hZ₀_le_R1 j ω), ?_⟩
    rw [neg_sub]; exact (sub_le_sub_left hZ0_nn _).trans_eq (sub_zero _) |>.trans (hB₀_le_R1 j)
  have hvar_le :
      ∑ j ∈ Finset.univ, ∫ ω, (Z j ω) ^ 2 ∂μ ≤ (R ^ 2 * WBar) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hterm (j : Fin n) :
        ∫ ω, (Z j ω) ^ 2 ∂μ ≤
          (R ^ 2 * ∫ ω, empWeight σ τ x (X j ω) ∂μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      have hZ₀_sq_int : Integrable (fun ω ↦ (Z₀ j ω) ^ 2) μ :=
        Integrable.of_bound ((hZ₀_meas j).pow_const 2).aestronglyMeasurable (R ^ 2)
          (Filter.Eventually.of_forall fun ω ↦
            (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) (hZ₀_norm j ω) 2))
      have hZ_sq_int_eq : ∫ ω, (Z j ω) ^ 2 ∂μ = (∫ ω, (Z₀ j ω) ^ 2 ∂μ) - B₀ j ^ 2 := by
        let L_r : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
          (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).flip (B₀ j)
        let L_l : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
          ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) (B₀ j)
        have h1_int : Integrable (fun ω ↦ L_r (Z₀ j ω)) μ := L_r.integrable_comp (hZ₀_int j)
        have h2_int : Integrable (fun ω ↦ L_l (Z₀ j ω)) μ := L_l.integrable_comp (hZ₀_int j)
        have hexp : ∀ ω, (Z j ω) ^ 2 =
            ((Z₀ j ω) ^ 2 - L_r (Z₀ j ω) - L_l (Z₀ j ω)) + B₀ j ^ 2 := by
          intro ω; dsimp [Z, L_r, L_l]; rw [sq, sq, sub_mul, mul_sub, mul_sub]; noncomm_ring
        have hsub1 := hZ₀_sq_int.sub h1_int; have hsub2 := hsub1.sub h2_int
        rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
          integral_add (f := fun ω ↦ (Z₀ j ω) ^ 2 - L_r (Z₀ j ω) - L_l (Z₀ j ω))
            (g := fun _ ↦ B₀ j ^ 2) hsub2 (integrable_const _),
          integral_sub (f := fun ω ↦ (Z₀ j ω) ^ 2 - L_r (Z₀ j ω))
            (g := fun ω ↦ L_l (Z₀ j ω)) hsub1 h2_int,
          integral_sub (f := fun ω ↦ (Z₀ j ω) ^ 2) (g := fun ω ↦ L_r (Z₀ j ω))
            hZ₀_sq_int h1_int,
          L_r.integral_comp_comm (hZ₀_int j), L_l.integral_comp_comm (hZ₀_int j), integral_const]
        have hB_def : ∫ ω, Z₀ j ω ∂μ = B₀ j := rfl
        simp only [hB_def, L_r, L_l, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
          probReal_univ, one_smul, ← sq]; abel
      have hBsq_psd : (B₀ j ^ 2).PosSemidef := by
        rw [show B₀ j ^ 2 = (B₀ j)ᴴ * B₀ j by
          rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, (hB₀_props j).1.eq]]
        exact Matrix.posSemidef_conjTranspose_mul_self (B₀ j)
      have hle1 : ∫ ω, (Z j ω) ^ 2 ∂μ ≤ ∫ ω, (Z₀ j ω) ^ 2 ∂μ :=
        hZ_sq_int_eq ▸ sub_le_self _ (Matrix.nonneg_iff_posSemidef.mpr hBsq_psd)
      have hle2 : ∫ ω, (Z₀ j ω) ^ 2 ∂μ ≤ R • B₀ j := by
        rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, show R • B₀ j - ∫ ω, (Z₀ j ω) ^ 2 ∂μ =
            ∫ ω, (R • Z₀ j ω - (Z₀ j ω) ^ 2) ∂μ by
          rw [integral_sub (f := fun ω ↦ R • Z₀ j ω) (g := fun ω ↦ (Z₀ j ω) ^ 2)
            (Integrable.smul R (hZ₀_int j)) hZ₀_sq_int, integral_smul]]
        exact integral_posSemidef ((Integrable.smul R (hZ₀_int j)).sub hZ₀_sq_int)
          (fun ω ↦ ((hZ₀_props j ω).1.smul R).sub (by
            change ((Z₀ j ω) ^ 2)ᵀ = (Z₀ j ω) ^ 2
            rw [sq, Matrix.transpose_mul, (hZ₀_props j ω).1.eq]))
          (fun ω ↦ Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (hZ₀_props j ω).2.2.2))
      have hle3 : R • B₀ j ≤
          (R ^ 2 * ∫ ω, empWeight σ τ x (X j ω) ∂μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, show
            (R ^ 2 * ∫ ω, empWeight σ τ x (X j ω) ∂μ) • (1 : Matrix (Fin d) (Fin d) ℝ) -
              R • B₀ j = R • ((R * ∫ ω, empWeight σ τ x (X j ω) ∂μ) •
                (1 : Matrix (Fin d) (Fin d) ℝ) - B₀ j) by rw [smul_sub, smul_smul]; ring_nf]
        exact (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (hB₀_props j).2.2)).smul hR_pos.le
      exact hle1.trans (hle2.trans hle3)
    calc ∑ j ∈ Finset.univ, ∫ ω, (Z j ω) ^ 2 ∂μ
      _ ≤ ∑ j ∈ Finset.univ,
          (R ^ 2 * ∫ ω, empWeight σ τ x (X j ω) ∂μ) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (R ^ 2 * WBar) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hWBar_pos : 0 < WBar := pos_of_mul_pos_right (ht_pos.trans_le ht_le) hR_pos.le
  have hV_norm : ‖∑ j ∈ Finset.univ, ∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ R ^ 2 * WBar :=
    (posSemidef_norm_le_of_le
      (Matrix.posSemidef_sum_integral_sq Finset.univ (fun j _ ↦ hZ_meas j) hZ_symm hZ_bdd)
      (Matrix.PosSemidef.one.smul (by positivity)) hvar_le).trans
      (opNorm_smul_one_le (by positivity))
  have hbern :=
    Matrix.matrix_bernstein_norm_eq hZ_ind hZ_meas hR_pos.le hZ_symm hZ_mean hZ_bdd ht_pos.le
  simp_rw [hsum_eq]; rw [show (Fintype.card (Fin d) : ℝ) = (d : ℝ) by simp] at hbern
  have hexp_b := bernstein_exp_le_of_bdd (norm_nonneg _) hV_norm hR_pos ht_pos.le
    (mul_pos (sq_pos_of_pos hR_pos) hWBar_pos) (by nlinarith)
  rw [show -(3 * t ^ 2) / (8 * (R ^ 2 * WBar)) =
    -(3 * t ^ 2) / (8 * R ^ 2 * WBar) by ring] at hexp_b
  exact hbern.trans (mul_le_mul_of_nonneg_left hexp_b (by positivity))

/-- **Appendix B, Step 2a**: Concentration bound for the empirical truncated kernel mass `W`
around its expectation `WBar`. -/
theorem step2_mass_concentration {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ind : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ j, AEMeasurable (X j) μ)
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    let WBar : ℝ := ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) ∂μ
    μ.real {ω | δ * WBar ≤ |empKernelMass Finset.univ (fun j ↦ X j ω) σ τ x - WBar|} ≤
      2 * Real.exp (-(3 * δ ^ 2 * WBar) / 8) := by
  intro WBar
  have hw_meas (j : Fin n) : AEMeasurable (fun ω ↦ empWeight σ τ x (X j ω)) μ :=
    (measurable_empWeight σ τ x).comp_aemeasurable (hX_meas j)
  have hw_int (j : Fin n) := integrable_empWeight (hX_meas j) σ τ x
  have hWBar_nn : 0 ≤ WBar :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ empWeight_nonneg σ τ x (X j ω)
  rcases eq_or_lt_of_le hWBar_nn with hW0 | hWpos
  · rw [← hW0]; simp only [mul_zero, sub_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · let emb : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun r ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hemb_meas : Measurable emb := measurable_id.smul measurable_const
    have hemb_norm (r : ℝ) : ‖emb r‖ = |r| := by
      apply le_antisymm
      · dsimp [emb]; rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg r) Matrix.l2_opNorm_one_le
      · simp [emb, Real.norm_eq_abs]
    let μ_w : Fin n → ℝ := fun j ↦ ∫ ω, empWeight σ τ x (X j ω) ∂μ
    let Z : Fin n → Ω → Matrix (Fin 1) (Fin 1) ℝ := fun j ω ↦
      emb (empWeight σ τ x (X j ω) - μ_w j)
    have hZ_ind : ProbabilityTheory.iIndepFun Z μ :=
      hX_ind.comp (fun j y ↦ emb (empWeight σ τ x y - μ_w j))
        (fun j ↦ hemb_meas.comp ((measurable_empWeight σ τ x).sub measurable_const))
    have hZ_meas (j : Fin n) : AEMeasurable (Z j) μ :=
      hemb_meas.comp_aemeasurable ((hw_meas j).sub aemeasurable_const)
    have hZ_symm (j : Fin n) (_ : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, (Z j ω).IsSymm :=
      Filter.Eventually.of_forall fun ω ↦ by ext i k; fin_cases i; fin_cases k; rfl
    have hZ_mean (j : Fin n) (_ : j ∈ Finset.univ) : ∫ ω, Z j ω ∂μ = 0 := by
      dsimp [Z, emb]; rw [integral_smul_const, integral_sub (hw_int j) (integrable_const _),
        integral_const]; simp [μ_w]
    have hμ_bounds (j : Fin n) : 0 ≤ μ_w j ∧ μ_w j ≤ 1 :=
      ⟨integral_nonneg fun ω ↦ empWeight_nonneg σ τ x (X j ω),
        (integral_mono (hw_int j) (integrable_const 1) fun ω ↦ empWeight_le_one σ τ x (X j ω)).trans
          (by simp)⟩
    have hZ_bdd (j : Fin n) (_ : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ 1 :=
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp [Z]; rw [hemb_norm, abs_le]
        have hw0 := empWeight_nonneg σ τ x (X j ω); have hw1 := empWeight_le_one σ τ x (X j ω)
        have ⟨hμ0, hμ1⟩ := hμ_bounds j; constructor <;> linarith
    have hsum_norm (ω : Ω) :
        |empKernelMass Finset.univ (fun j ↦ X j ω) σ τ x - WBar| = ‖∑ j ∈ Finset.univ, Z j ω‖ := by
      have hsum : ∑ j ∈ Finset.univ, Z j ω =
          emb (empKernelMass Finset.univ (fun j ↦ X j ω) σ τ x - WBar) := by
        dsimp [Z, emb, WBar, μ_w]; rw [← Finset.sum_smul, Finset.sum_sub_distrib, empKernelMass_def]
      rw [hsum, hemb_norm]
    have hvar_le : ‖∑ j ∈ Finset.univ, ∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ WBar := by
      have hterm (j : Fin n) : ‖∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ μ_w j := by
        calc ‖∫ ω, (Z j ω) ^ 2 ∂μ‖
          _ ≤ ∫ ω, ‖(Z j ω) ^ 2‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ ω, (empWeight σ τ x (X j ω) - μ_w j) ^ 2 ∂μ :=
              integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
                dsimp [Z, emb]; rw [smul_pow, one_pow, hemb_norm, abs_sq])
          _ ≤ ∫ ω, empWeight σ τ x (X j ω) ∂μ := by
              have hw_sq_int : Integrable (fun ω ↦ empWeight σ τ x (X j ω) ^ 2) μ :=
                Integrable.of_bound ((hw_meas j).pow_const 2).aestronglyMeasurable 1
                  (Filter.Eventually.of_forall fun ω ↦ by
                    rw [Real.norm_of_nonneg (sq_nonneg _)]
                    have := empWeight_nonneg σ τ x (X j ω)
                    have := empWeight_le_one σ τ x (X j ω); nlinarith)
              have hexp : ∀ ω, (empWeight σ τ x (X j ω) - μ_w j) ^ 2 =
                  (empWeight σ τ x (X j ω) ^ 2 - 2 * μ_w j * empWeight σ τ x (X j ω)) +
                    μ_w j ^ 2 := fun ω ↦ by ring
              have hsub1 := hw_sq_int.sub ((hw_int j).const_mul (2 * μ_w j))
              rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
                integral_add (f := fun ω ↦ empWeight σ τ x (X j ω) ^ 2 -
                  2 * μ_w j * empWeight σ τ x (X j ω)) (g := fun _ ↦ μ_w j ^ 2)
                  hsub1 (integrable_const _),
                integral_sub (f := fun ω ↦ empWeight σ τ x (X j ω) ^ 2)
                  (g := fun ω ↦ 2 * μ_w j * empWeight σ τ x (X j ω))
                  hw_sq_int ((hw_int j).const_mul (2 * μ_w j)),
                integral_const_mul, integral_const]
              have hμ_eq : ∫ ω, empWeight σ τ x (X j ω) ∂μ = μ_w j := rfl
              rw [hμ_eq]; simp only [probReal_univ, smul_eq_mul, one_mul]
              have hle_w : ∫ ω, empWeight σ τ x (X j ω) ^ 2 ∂μ ≤ μ_w j :=
                integral_mono hw_sq_int (hw_int j) fun ω ↦ by
                  have := empWeight_nonneg σ τ x (X j ω)
                  have := empWeight_le_one σ τ x (X j ω); nlinarith
              nlinarith [sq_nonneg (μ_w j)]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    have hbern := Matrix.matrix_bernstein_norm_eq hZ_ind hZ_meas zero_le_one hZ_symm hZ_mean hZ_bdd
      (mul_nonneg hδ_pos.le hWpos.le)
    simp_rw [hsum_norm]; rw [show (Fintype.card (Fin 1) : ℝ) = 1 by simp, mul_one] at hbern
    refine hbern.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← show -(3 * (δ * WBar) ^ 2) / (8 * WBar) = -(3 * δ ^ 2 * WBar) / 8 by
      field_simp [hWpos.ne']]
    exact bernstein_exp_le_of_bdd (norm_nonneg _) hvar_le zero_lt_one
      (mul_nonneg hδ_pos.le hWpos.le) hWpos (by nlinarith)

/-- **Appendix B, Step 2b**: Concentration bound for the empirical weighted mean shift `b`
around its expectation `bBar` via Jordan-Wielandt symmetric vector dilation. -/
theorem step2_meanShift_concentration {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ind : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ j, AEMeasurable (X j) μ)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs_pos : 0 < s)
    (hs_le : s ≤ (1 / 2) * τ * σ * ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) ∂μ) :
    let bBar : EuclideanSpace ℝ (Fin d) :=
      ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) • (X j ω - x) ∂μ
    let WBar : ℝ := ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) ∂μ
    μ.real {ω | s ≤ ‖empMeanShift Finset.univ (fun j ↦ X j ω) σ τ x - bBar‖} ≤
      2 * ((d : ℝ) + 1) * Real.exp (-(3 * s ^ 2) / (8 * τ ^ 2 * σ ^ 2 * WBar)) := by
  intro bBar WBar
  let g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    empWeight σ τ x y • (y - x)
  have hg₀_meas : Measurable g₀ :=
    (measurable_empWeight σ τ x).smul (measurable_id.sub measurable_const)
  let v₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ g₀ (X j ω)
  have hv₀_meas (j : Fin n) : AEMeasurable (v₀ j) μ := hg₀_meas.comp_aemeasurable (hX_meas j)
  have hv₀_norm (j : Fin n) (ω : Ω) : ‖v₀ j ω‖ ≤ τ * σ :=
    norm_empWeight_smul_sub_le hσ hτ x (X j ω)
  have hv₀_int (j : Fin n) : Integrable (v₀ j) μ :=
    Integrable.of_bound (hv₀_meas j).aestronglyMeasurable (τ * σ)
      (Filter.Eventually.of_forall (hv₀_norm j))
  let m₀ : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ ∫ ω, v₀ j ω ∂μ
  have hm₀_norm (j : Fin n) : ‖m₀ j‖ ≤ τ * σ := (norm_integral_le_integral_norm _).trans
    ((integral_mono (hv₀_int j).norm (integrable_const _) (hv₀_norm j)).trans (by simp))
  let v : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ v₀ j ω - m₀ j
  let L := (EuclideanSpace.hermitDilationLI (Fin d)).toLinearMap.toContinuousLinearMap
  let Z : Fin n → Ω → Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ := fun j ω ↦ L (v j ω)
  have hZ_eq (j : Fin n) (ω : Ω) : Z j ω = EuclideanSpace.hermitDilation (v j ω) :=
    EuclideanSpace.hermitDilationLI_apply (v j ω)
  have hZ_ind : ProbabilityTheory.iIndepFun Z μ :=
    hX_ind.comp (fun j y ↦ L (g₀ y - m₀ j))
      (fun j ↦ L.continuous.measurable.comp (hg₀_meas.sub measurable_const))
  have hZ_meas (j : Fin n) : AEMeasurable (Z j) μ :=
    L.continuous.measurable.comp_aemeasurable ((hv₀_meas j).sub aemeasurable_const)
  have hZ_symm (j : Fin n) (_ : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, (Z j ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ by rw [hZ_eq]; exact EuclideanSpace.isSymm_hermitDilation _
  have hZ_mean (j : Fin n) (_ : j ∈ Finset.univ) : ∫ ω, Z j ω ∂μ = 0 := by
    have hv_int : Integrable (v j) μ := (hv₀_int j).sub (integrable_const (m₀ j))
    change ∫ ω, L (v j ω) ∂μ = 0; rw [L.integral_comp_comm hv_int]
    have h0 : ∫ ω, v j ω ∂μ = 0 := by
      dsimp [v]; rw [integral_sub (hv₀_int j) (integrable_const (m₀ j)), integral_const]; simp [m₀]
    rw [h0, map_zero]
  have hZ_bdd (j : Fin n) (_ : j ∈ Finset.univ) : ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ 2 * τ * σ :=
    Filter.Eventually.of_forall fun ω ↦ by
      rw [hZ_eq, EuclideanSpace.norm_hermitDilation]
      exact (norm_sub_le _ _).trans ((add_le_add (hv₀_norm j ω) (hm₀_norm j)).trans_eq (by ring))
  have hsum_norm (ω : Ω) :
      ‖empMeanShift Finset.univ (fun j ↦ X j ω) σ τ x - bBar‖ = ‖∑ j ∈ Finset.univ, Z j ω‖ := by
    have hvec : empMeanShift Finset.univ (fun j ↦ X j ω) σ τ x - bBar = ∑ j ∈ Finset.univ, v j ω :=
      by rw [empMeanShift_def, ← Finset.sum_sub_distrib]
    have hmat : ∑ j ∈ Finset.univ, Z j ω =
        EuclideanSpace.hermitDilation (∑ j ∈ Finset.univ, v j ω) := by
      rw [← map_sum L (fun j ↦ v j ω) Finset.univ]; exact EuclideanSpace.hermitDilationLI_apply _
    rw [hvec, hmat, EuclideanSpace.norm_hermitDilation]
  have hWBar_pos : 0 < WBar := pos_of_mul_pos_right (hs_pos.trans_le hs_le) (by positivity)
  have hvar_le : ‖∑ j ∈ Finset.univ, ∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ τ ^ 2 * σ ^ 2 * WBar := by
    have hterm (j : Fin n) :
        ‖∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ τ ^ 2 * σ ^ 2 * ∫ ω, empWeight σ τ x (X j ω) ∂μ := by
      have hv₀_sq_int : Integrable (fun ω ↦ ‖v₀ j ω‖ ^ 2) μ :=
        Integrable.of_bound ((hv₀_meas j).norm.pow_const 2).aestronglyMeasurable ((τ * σ) ^ 2)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hv₀_norm j ω) 2)
      let innerCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (m₀ j)
      have hinner_int : Integrable (fun ω ↦ inner ℝ (v₀ j ω) (m₀ j)) μ :=
        (innerCLM.integrable_comp (hv₀_int j)).congr (Filter.Eventually.of_forall fun ω ↦ by
          change inner ℝ (m₀ j) (v₀ j ω) = inner ℝ (v₀ j ω) (m₀ j); exact real_inner_comm _ _)
      have hinner_val : ∫ ω, inner ℝ (v₀ j ω) (m₀ j) ∂μ = ‖m₀ j‖ ^ 2 := by
        have hcomm : ∫ ω, inner ℝ (m₀ j) (v₀ j ω) ∂μ = inner ℝ (m₀ j) (m₀ j) :=
          innerCLM.integral_comp_comm (hv₀_int j)
        rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _), hcomm,
          real_inner_self_eq_norm_sq]
      have hv_var_le : ∫ ω, ‖v j ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖v₀ j ω‖ ^ 2 ∂μ := by
        have hexp : ∀ ω, ‖v j ω‖ ^ 2 =
            (‖v₀ j ω‖ ^ 2 - 2 * inner ℝ (v₀ j ω) (m₀ j)) + ‖m₀ j‖ ^ 2 :=
          fun ω ↦ norm_sub_sq_real (v₀ j ω) (m₀ j)
        have hsub1 := hv₀_sq_int.sub (hinner_int.const_mul 2)
        rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
          integral_add (f := fun ω ↦ ‖v₀ j ω‖ ^ 2 - 2 * inner ℝ (v₀ j ω) (m₀ j))
            (g := fun _ ↦ ‖m₀ j‖ ^ 2) hsub1 (integrable_const _),
          integral_sub (f := fun ω ↦ ‖v₀ j ω‖ ^ 2)
            (g := fun ω ↦ 2 * inner ℝ (v₀ j ω) (m₀ j)) hv₀_sq_int (hinner_int.const_mul 2),
          integral_const_mul, integral_const, hinner_val]
        simp only [probReal_univ, smul_eq_mul, one_mul]; nlinarith [sq_nonneg ‖m₀ j‖]
      have hv₀_var_le : ∫ ω, ‖v₀ j ω‖ ^ 2 ∂μ ≤ τ ^ 2 * σ ^ 2 * ∫ ω, empWeight σ τ x (X j ω) ∂μ := by
        rw [← integral_const_mul]
        exact integral_mono hv₀_sq_int ((integrable_empWeight (hX_meas j) σ τ x).const_mul _)
          fun ω ↦ norm_empWeight_smul_sub_sq_le σ τ x (X j ω)
      calc ‖∫ ω, (Z j ω) ^ 2 ∂μ‖
        _ ≤ ∫ ω, ‖(Z j ω) ^ 2‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ ω, ‖v j ω‖ ^ 2 ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
            simp only [hZ_eq]; simpa only [one_smul, Finset.sum_singleton, one_mul] using
              EuclideanSpace.norm_sum_smul_hermitDilation_sq ({j} : Finset (Fin n))
                (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ ↦ v j ω))
        _ ≤ τ ^ 2 * σ ^ 2 * ∫ ω, empWeight σ τ x (X j ω) ∂μ := hv_var_le.trans hv₀_var_le
    calc ‖∑ j ∈ Finset.univ, ∫ ω, (Z j ω) ^ 2 ∂μ‖
      _ ≤ ∑ j ∈ Finset.univ, ‖∫ ω, (Z j ω) ^ 2 ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ, τ ^ 2 * σ ^ 2 * ∫ ω, empWeight σ τ x (X j ω) ∂μ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = τ ^ 2 * σ ^ 2 * WBar := by rw [← Finset.mul_sum]
  have hbern := Matrix.matrix_bernstein_norm_eq hZ_ind hZ_meas (by positivity)
    hZ_symm hZ_mean hZ_bdd hs_pos.le
  simp_rw [hsum_norm]
  rw [show (Fintype.card (Fin d ⊕ Fin 1) : ℝ) = (d : ℝ) + 1 by simp] at hbern
  have hMt : (2 * τ * σ) * s ≤ τ ^ 2 * σ ^ 2 * WBar := by
    rw [show 2 * τ * σ * s = 2 * (τ * σ * s) by ring,
      show τ ^ 2 * σ ^ 2 * WBar = 2 * (τ * σ * ((1 / 2) * τ * σ * WBar)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_le (by positivity)) zero_le_two
  have hexp_b := bernstein_exp_le_of_bdd (norm_nonneg _) hvar_le (by positivity) hs_pos.le
    (mul_pos (mul_pos (sq_pos_of_pos hτ) (sq_pos_of_pos hσ)) hWBar_pos) hMt
  rw [show -(3 * s ^ 2) / (8 * (τ ^ 2 * σ ^ 2 * WBar)) =
      -(3 * s ^ 2) / (8 * τ ^ 2 * σ ^ 2 * WBar) by ring] at hexp_b
  exact hbern.trans (mul_le_mul_of_nonneg_left hexp_b (by positivity))

end MomentsConcentration

end Papers.arxiv_2609_16497
