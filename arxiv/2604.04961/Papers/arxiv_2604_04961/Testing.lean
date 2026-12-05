module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Vallarino,
   "Identification and Inference in Nonlinear Dynamic Network Models",
   arXiv:2604.04961 (v1), https://arxiv.org/abs/2604.04961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2604_04961.HighDim
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nonlinear Network Dynamics: Hypothesis Testing for Network Dependence

This module formalizes Section 7 of Diego Vallarino,
*"Identification and Inference in Nonlinear Dynamic Network Models"* (`arXiv:2604.04961v1`,
`main.tex`):

1. **Deviation matrix under `H₀ : A = 0` and `H₁ : A ≠ 0` (Sections 7.1--7.2)**: exact algebraic
   characterization `Δ = Γ₁ - (1 - δ) Γ₀ = A D_f Γ₀` and equivalence `Δ = 0 ↔ A = 0` when
   `IsUnit D_f` and `IsUnit Γ₀`.
2. **Null distribution (Theorem 7.1)**: an explicit Gaussian counterexample showing that the
   unstandardized Frobenius statistic `T T_n = T ‖Δ̂‖_F²` converges to a non-pivotal weighted
   chi-squared law (`4 Z²` for `n = 1` with `Σ_Δ = 4`, which is not `χ²_q` for any `q`), together
   with the exact weighted chi-squared limit `‖Z‖²` and the sharp Studentized Wald repair
   `T vec(Δ̂)ᵀ V̂⁻¹ vec(Δ̂) → χ²_{n²}`.
3. **Power and consistency (Theorem 7.2)**: explicit counterexamples showing both that unscaled
   `T_n = ‖Δ̂‖_F²` converges to the finite constant `‖Δ‖_F² < ∞` rather than diverging to `∞`
   and that singular `D_f` yields `Δ = 0` despite `‖A‖_F > c > 0`, paired with sharp consistency
   and `P(T · Stat ≥ M) → 1` divergence theorems under `IsUnit D_f`, `IsUnit Γ₀`, and `A ≠ 0`.
4. **High-dimensional spectral test (Theorem 7.3)**: explicit counterexamples exhibiting both the
   omitted `Γ₀` factor (`S_n → ρ(A D_f Γ₀) ≠ ρ(A D_f)`) and Jordan-block spectral discontinuity
   in growing dimension (`ρ(J_m) = 0 ↛ ρ(J_m + E_m) ≥ 1/2`), paired with sharp symmetric Weyl and
   diagonalizable Bauer--Fike spectral test consistency theorems.

## Main declarations

- **Deviation matrix identities (Sections 7.1--7.2)**:
  `Papers.«arxiv-2604.04961».deviationMatrix_eq_mul_of_popMoment_zero`,
  `Papers.«arxiv-2604.04961».deviationMatrix_eq_zero_of_zero`,
  `Papers.«arxiv-2604.04961».deviationMatrix_eq_zero_iff`.
- **Null distribution counterexample and repairs (Theorem 7.1)**:
  `Papers.«arxiv-2604.04961».thm_7_1_counterexample`,
  `Papers.«arxiv-2604.04961».thm_7_1_unstandardized_weighted_chiSquared`,
  `Papers.«arxiv-2604.04961».thm_7_1_wald_chiSquared`.
- **Consistency counterexamples and repairs (Theorem 7.2)**:
  `Papers.«arxiv-2604.04961».thm_7_2_counterexample_unscaled_bounded`,
  `Papers.«arxiv-2604.04961».thm_7_2_counterexample_singular_Df`,
  `Papers.«arxiv-2604.04961».tendsto_deviationMatrix_inProb`,
  `Papers.«arxiv-2604.04961».thm_7_2_frob_limit_and_divergence`,
  `Papers.«arxiv-2604.04961».thm_7_2_wald_divergence`.
- **High-dimensional spectral test counterexamples and repairs (Theorem 7.3)**:
  `Papers.«arxiv-2604.04961».specTestStat_le_frobenius_norm`,
  `Papers.«arxiv-2604.04961».thm_7_3_counterexample_missing_gamma0`,
  `Papers.«arxiv-2604.04961».thm_7_3_counterexample_jordan_discontinuity`,
  `Papers.«arxiv-2604.04961».abs_spectralRadiusReal_sub_le_of_isSymm`,
  `Papers.«arxiv-2604.04961».thm_7_3_symmetric_weyl_consistency`,
  `Papers.«arxiv-2604.04961».thm_7_3_symmetric_weyl_consistency_at_identity`,
  `Papers.«arxiv-2604.04961».thm_7_3_bauer_fike_upper_bound`,
  `Papers.«arxiv-2604.04961».thm_7_3_diagonalizable_consistency`.

## Source correspondence

- Section 7 (`\label{eq:7.H0}`, `\label{eq:7.H1}`, `\label{eq:7.nullB}`, `\label{eq:7.restriction}`,
  `\label{eq:7.nullmoment}`, `\label{eq:7.delta}`, `\label{eq:7.delta0}`, `\label{eq:7.deltahat}`,
  `\label{eq:7.stat}`, `\label{eq:7.spec}`, `\label{eq:7.chi}`, `\label{eq:7.alt}`,
  `\label{eq:7.consistency}`, `\label{eq:7.rho}`, `\label{eq:7.speccons}`):
  `deviationMatrix_eq_mul_of_popMoment_zero`, `deviationMatrix_eq_zero_of_zero`,
  `deviationMatrix_eq_zero_iff`, `thm_7_1_counterexample`,
  `thm_7_1_unstandardized_weighted_chiSquared`, `thm_7_1_wald_chiSquared`,
  `thm_7_2_counterexample_unscaled_bounded`, `thm_7_2_counterexample_singular_Df`,
  `tendsto_deviationMatrix_inProb`, `thm_7_2_frob_limit_and_divergence`,
  `thm_7_2_wald_divergence`, `specTestStat_le_frobenius_norm`,
  `thm_7_3_counterexample_missing_gamma0`, `thm_7_3_counterexample_jordan_discontinuity`,
  `abs_spectralRadiusReal_sub_le_of_isSymm`, `thm_7_3_symmetric_weyl_consistency`,
  `thm_7_3_symmetric_weyl_consistency_at_identity`, `thm_7_3_bauer_fike_upper_bound`,
  `thm_7_3_diagonalizable_consistency`.

## Formalization notes

See `README.md#formalization-notes` for full details on Theorems 7.3, 7.4, and 7.5, each
paired here with explicit Lean counterexamples and sharp repaired theorems.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_04961

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private lemma norm_le_l2_opNorm_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    ‖μ‖ ≤ ‖M‖ := by
  have h1 : ‖μ‖ ≤ ‖M‖ * ‖(1 : Matrix n n ℂ)‖ := spectrum.norm_le_norm_mul_of_mem hμ
  have h2 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hv : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (1 : Matrix n n ℂ) v = v := by
      ext i
      simp
    rw [hv, one_mul]
  exact h1.trans (mul_le_of_le_one_right (norm_nonneg M) h2)

private lemma l2_opNorm_map_ofReal_le_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) :
    ‖X.map Complex.ofRealHom‖ ≤ (open scoped Matrix.Norms.Frobenius in ‖X‖) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (open scoped Matrix.Norms.Frobenius in norm_nonneg X) fun v ↦ ?_
  let vr : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (v j).re)
  let vi : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (v j).im)
  have hv_sq : ‖v‖ ^ 2 = ‖vr‖ ^ 2 + ‖vi‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, vr, vi]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : ∀ i : n,
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (X.map Complex.ofRealHom) v) i).re =
        (X.toEuclideanLin vr) i := by
    intro i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, vr]
  have him : ∀ i : n,
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (X.map Complex.ofRealHom) v) i).im =
        (X.toEuclideanLin vi) i := by
    intro i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, vi]
  have hy_sq :
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (X.map Complex.ofRealHom) v‖ ^ 2 =
        ‖X.toEuclideanLin vr‖ ^ 2 + ‖X.toEuclideanLin vi‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hre i, ← him i]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hfro_nn : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖X‖) :=
    open scoped Matrix.Norms.Frobenius in norm_nonneg X
  refine le_of_sq_le_sq ?_ (mul_nonneg hfro_nn (norm_nonneg v))
  rw [hy_sq, mul_pow, hv_sq, mul_add]
  have hvr_sq :
      ‖X.toEuclideanLin vr‖ ^ 2 ≤ (open scoped Matrix.Norms.Frobenius in ‖X‖) ^ 2 * ‖vr‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_frobenius_mul X vr) 2
  have hvi_sq :
      ‖X.toEuclideanLin vi‖ ^ 2 ≤ (open scoped Matrix.Norms.Frobenius in ‖X‖) ^ 2 * ‖vi‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_frobenius_mul X vi) 2
  exact add_le_add hvr_sq hvi_sq

private lemma l2_opNorm_le_frobenius_real {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) :
    ‖X‖ ≤ (open scoped Matrix.Norms.Frobenius in ‖X‖) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (open scoped Matrix.Norms.Frobenius in norm_nonneg X) fun v ↦
      Matrix.norm_toEuclideanLin_le_frobenius_mul X v

private lemma spectrum_eq_range_of_diagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (V : Matrix n n ℂ) (lam : n → ℂ)
    (hV : IsUnit V) (hdiag : M.map Complex.ofRealHom = V * Matrix.diagonal lam * V⁻¹) :
    spectrum ℂ (M.map Complex.ofRealHom) = Set.range lam := by
  ext μ
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := thm_6_2_bauer_fike_bound M M V lam hV hdiag hμ
    simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hk
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    rw [spectrum.mem_iff]
    intro hu
    have hV_det : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    have hVinv_unit : IsUnit V⁻¹ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact hV_det.inv
    let D : Matrix n n ℂ := Matrix.diagonal (fun j ↦ lam k - lam j)
    have hconj : V⁻¹ * (algebraMap ℂ (Matrix n n ℂ) (lam k) - M.map Complex.ofRealHom) * V = D := by
      rw [hdiag, Algebra.algebraMap_eq_smul_one]
      have hsmul : lam k • (1 : Matrix n n ℂ) = V * (lam k • (1 : Matrix n n ℂ)) * V⁻¹ := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hV_det]
      rw [hsmul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      calc
        V⁻¹ * (V * (lam k • (1 : Matrix n n ℂ) - Matrix.diagonal lam) * V⁻¹) * V
            = (V⁻¹ * V) * (lam k • (1 : Matrix n n ℂ) - Matrix.diagonal lam) * (V⁻¹ * V) := by
              simp only [Matrix.mul_assoc]
        _ = lam k • (1 : Matrix n n ℂ) - Matrix.diagonal lam := by
              rw [Matrix.nonsing_inv_mul _ hV_det, Matrix.one_mul, Matrix.mul_one]
        _ = D := by
              ext i j
              by_cases hij : i = j
              · subst hij
                simp [D]
              · simp [D, hij]
    have hD_unit : IsUnit D := by
      rw [← hconj]
      exact (hVinv_unit.mul hu).mul hV
    have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv D hD_det) k) k
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at h1
    · simp [D] at h1
    · intro j _ hne
      simp [D, hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem

end L2OpHelpers

open scoped Matrix.Norms.Frobenius

/-! ### Section 7.1--7.2: Deviation Matrix Identities under Null and Alternative -/

section DeviationIdentities

/-- Under the population moment restriction `Γ₁ = [(1 - δ) I + A D_f] Γ₀`, the deviation matrix
`Δ = Γ₁ - (1 - δ) Γ₀` equals `A D_f Γ₀`. -/
theorem deviationMatrix_eq_mul_of_popMoment_zero {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f Γ₀ Γ₁ A : Matrix n n ℝ)
    (hM : popMoment δ D_f Γ₀ Γ₁ A = 0) :
    deviationMatrix δ Γ₀ Γ₁ = A * D_f * Γ₀ := by
  rw [popMoment_def, sub_eq_zero] at hM
  rw [deviationMatrix_def, hM, effectiveOperator_def, Matrix.add_mul, smul_mul_assoc,
    Matrix.one_mul, add_sub_cancel_left, Matrix.mul_assoc]

/-- Under the null hypothesis `A = 0` and population moment restriction `M(0) = 0`, we have
`Γ₁ = (1 - δ) Γ₀` and `Δ = 0`. -/
theorem deviationMatrix_eq_zero_of_zero {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f Γ₀ Γ₁ : Matrix n n ℝ)
    (hM : popMoment δ D_f Γ₀ Γ₁ 0 = 0) :
    Γ₁ = (1 - δ) • Γ₀ ∧ deviationMatrix δ Γ₀ Γ₁ = 0 := by
  have hΔ : deviationMatrix δ Γ₀ Γ₁ = 0 := by
    simpa only [popMoment_zero] using hM
  refine ⟨?_, hΔ⟩
  rw [deviationMatrix_def, sub_eq_zero] at hΔ
  exact hΔ

/-- When `D_f` and `Γ₀` are invertible and `Γ₁ = [(1 - δ) I + A D_f] Γ₀`, the deviation matrix
`Δ = Γ₁ - (1 - δ) Γ₀` vanishes if and only if `A = 0`. -/
theorem deviationMatrix_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀)
    (Γ₁ A : Matrix n n ℝ) (hM : popMoment δ D_f Γ₀ Γ₁ A = 0) :
    deviationMatrix δ Γ₀ Γ₁ = 0 ↔ A = 0 := by
  rw [deviationMatrix_eq_mul_of_popMoment_zero δ D_f Γ₀ Γ₁ A hM]
  have hU : IsUnit (D_f * Γ₀) := hDf.mul hΓ₀
  have hdet : IsUnit (D_f * Γ₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.zero_mul, Matrix.zero_mul]⟩
  calc
    A = A * ((D_f * Γ₀) * (D_f * Γ₀)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (A * D_f * Γ₀) * (D_f * Γ₀)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.zero_mul]

end DeviationIdentities

/-! ### Section 7.4: Null Distribution Counterexample and Sharp Repairs (Theorem 7.1) -/

section NullDistribution

private lemma norm_toLp_vec_eq_frobenius {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    ‖WithLp.toLp 2 X.vec‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma frobTestStat_eq_norm_sq_toLp {n : Type*} [Fintype n]
    (c : ℝ) (X : Matrix n n ℝ) :
    c ^ 2 * frobTestStat X = ‖WithLp.toLp 2 (c • X.vec)‖ ^ 2 := by
  have hsmul : WithLp.toLp 2 (c • X.vec) = c • WithLp.toLp 2 X.vec := rfl
  rw [frobTestStat_def, hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_toLp_vec_eq_frobenius]

/-- **Non-pivotal unstandardized Frobenius null limit**:
Under `H₀ : A = 0` on `n = Unit` with `δ = 1`, `D_f = 1`, `Γ₀ = 1`, `Γ₁ = 0`, and asymptotic
variance `Σ_Δ = 4 • I_1`, the scaled Frobenius statistic `T ‖Δ̂_T‖_F²` converges in distribution
to `4 Z²` (`Z ~ N(0, 1)`), whose law is not equal to `chiSquaredMeasure q` for any `q : ℝ`. -/
theorem thm_7_1_counterexample :
    let δ : ℝ := 1
    let D_f : Matrix Unit Unit ℝ := 1
    let A : Matrix Unit Unit ℝ := 0
    let Γ₀ : Matrix Unit Unit ℝ := 1
    let Γ₁ : Matrix Unit Unit ℝ := 0
    let scale : ℕ → ℝ := fun T ↦ √(T : ℝ)
    let Δ_hat : ℕ → ℝ → Matrix Unit Unit ℝ :=
      fun T ω ↦ Matrix.of fun _ _ ↦ (2 / √(T : ℝ)) * ω
    let Z : ℝ → EuclideanSpace ℝ (Unit × Unit) :=
      fun ω ↦ WithLp.toLp 2 (fun _ ↦ 2 * ω)
    popMoment δ D_f Γ₀ Γ₁ A = 0 ∧
      HasLaw Z (multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Unit × Unit) (Unit × Unit) ℝ)))
        (gaussianReal 0 1) ∧
      TendstoInDistribution (fun T ω ↦ WithLp.toLp 2 (scale T • (Δ_hat T ω).vec))
        atTop Z (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) ∧
      TendstoInDistribution (fun T ω ↦ (scale T) ^ 2 * frobTestStat (Δ_hat T ω))
        atTop (fun ω : ℝ ↦ 4 * ω ^ 2) (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) ∧
      ∀ q : ℝ, (gaussianReal 0 1).map (fun ω : ℝ ↦ 4 * ω ^ 2) ≠
        TauCeti.Probability.chiSquaredMeasure q := by
  dsimp only
  let scale : ℕ → ℝ := fun T ↦ √(T : ℝ)
  let Δ_hat : ℕ → ℝ → Matrix Unit Unit ℝ :=
    fun T ω ↦ Matrix.of fun _ _ ↦ (2 / √(T : ℝ)) * ω
  let Z : ℝ → EuclideanSpace ℝ (Unit × Unit) :=
    fun ω ↦ WithLp.toLp 2 (fun _ ↦ 2 * ω)
  have hM : popMoment 1 (1 : Matrix Unit Unit ℝ) 1 0 0 = 0 := by
    rw [popMoment_def, effectiveOperator_def]
    simp
  have hZ_meas : Measurable Z :=
    ((EuclideanSpace.equiv (Unit × Unit) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul continuous_id)).measurable
  have huniv : (Finset.univ : Finset (Unit × Unit)) = {((), ())} := by
    ext ⟨⟨⟩, ⟨⟩⟩
    simp
  have hZ_law : HasLaw Z
      (multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Unit × Unit) (Unit × Unit) ℝ)))
      (gaussianReal 0 1) := by
    have hconst_meas : Measurable (fun ω : ℝ ↦ fun _ : Unit × Unit ↦ ω) :=
      (continuous_pi fun _ ↦ continuous_id).measurable
    have hpi : Measure.pi (fun _ : Unit × Unit ↦ gaussianReal (0 : ℝ) 1) =
        (gaussianReal (0 : ℝ) 1).map (fun ω : ℝ ↦ fun _ : Unit × Unit ↦ ω) := by
      refine Measure.pi_eq fun E hE ↦ ?_
      rw [Measure.map_apply hconst_meas (MeasurableSet.univ_pi hE)]
      have hpre : (fun ω : ℝ ↦ fun _ : Unit × Unit ↦ ω) ⁻¹' (Set.univ.pi E) = E ((), ()) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        exact ⟨fun h ↦ h ((), ()), fun h ⟨⟨⟩, ⟨⟩⟩ ↦ h⟩
      rw [hpre, huniv, Finset.prod_singleton]
    have htoLp_meas :
        Measurable (WithLp.toLp 2 : (Unit × Unit → ℝ) → EuclideanSpace ℝ (Unit × Unit)) :=
      (EuclideanSpace.equiv (Unit × Unit) ℝ).symm.continuous.measurable
    have h1 : (gaussianReal (0 : ℝ) 1).map
        (fun ω : ℝ ↦ WithLp.toLp 2 (fun _ : Unit × Unit ↦ ω)) =
        multivariateGaussian 0 (1 : Matrix (Unit × Unit) (Unit × Unit) ℝ) := by
      have h0_eq : (fun i : Unit × Unit ↦
          gaussianReal (WithLp.ofLp (0 : EuclideanSpace ℝ (Unit × Unit)) i) 1) =
          fun _ : Unit × Unit ↦ gaussianReal (0 : ℝ) 1 := rfl
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi, h0_eq, hpi,
        Measure.map_map htoLp_meas hconst_meas]
      rfl
    have h4 : (gaussianReal (0 : ℝ) 1).map Z =
        multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Unit × Unit) (Unit × Unit) ℝ)) := by
      have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Unit × Unit)) Matrix.PosSemidef.one
        (0 : EuclideanSpace ℝ (Unit × Unit)) (2 : ℝ)
      have hcov : (2 : ℝ) ^ 2 • (1 : Matrix (Unit × Unit) (Unit × Unit) ℝ) = (4 : ℝ) • 1 := by
        norm_num
      have hmean : (0 : EuclideanSpace ℝ (Unit × Unit)) + (2 : ℝ) • 0 = 0 := by simp
      rw [hcov, hmean] at haff
      have hinner_meas : Measurable (fun ω : ℝ ↦ WithLp.toLp 2 (fun _ : Unit × Unit ↦ ω)) :=
        htoLp_meas.comp hconst_meas
      have hlin_meas : Measurable (fun z : EuclideanSpace ℝ (Unit × Unit) ↦
          (0 : EuclideanSpace ℝ (Unit × Unit)) + (2 : ℝ) • z) := by fun_prop
      rw [← haff, ← h1, Measure.map_map hlin_meas hinner_meas]
      congr 1
      funext ω
      ext p
      simp [Z]
    exact ⟨hZ_meas.aemeasurable, h4⟩
  have hev_vec : ∀ᶠ T : ℕ in atTop,
      (fun ω : ℝ ↦ WithLp.toLp 2 (scale T • (Δ_hat T ω).vec)) = Z := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    funext ω
    ext p
    have hsqrt_ne : √(T : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < T))).ne'
    change scale T * Δ_hat T ω p.2 p.1 = 2 * ω
    dsimp only [scale, Δ_hat]
    rw [Matrix.of_apply]
    field_simp [hsqrt_ne]
  have hclt : TendstoInDistribution (fun T ω ↦ WithLp.toLp 2 (scale T • (Δ_hat T ω).vec))
      atTop Z (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) := by
    have hmeas_T : ∀ T : ℕ,
        AEMeasurable (fun ω : ℝ ↦ WithLp.toLp 2 (scale T • (Δ_hat T ω).vec))
          (gaussianReal 0 1) := fun T ↦ by
      have hc : Continuous (fun ω : ℝ ↦ WithLp.toLp 2 (scale T • (Δ_hat T ω).vec)) :=
        (EuclideanSpace.equiv (Unit × Unit) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul (continuous_const.mul continuous_id))
      exact hc.measurable.aemeasurable
    refine ⟨hmeas_T, hZ_law.aemeasurable, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_vec] with T hT
    rw [hT]
  have hev_stat : ∀ᶠ T : ℕ in atTop,
      (fun ω : ℝ ↦ (scale T) ^ 2 * frobTestStat (Δ_hat T ω)) = fun ω : ℝ ↦ 4 * ω ^ 2 := by
    filter_upwards [hev_vec] with T hT
    funext ω
    rw [frobTestStat_eq_norm_sq_toLp, congrFun hT ω, EuclideanSpace.norm_sq_eq,
      huniv, Finset.sum_singleton]
    dsimp only [Z]
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    ring
  have hstat : TendstoInDistribution (fun T ω ↦ (scale T) ^ 2 * frobTestStat (Δ_hat T ω))
      atTop (fun ω : ℝ ↦ 4 * ω ^ 2) (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) := by
    have hmeas_s : ∀ T : ℕ,
        AEMeasurable (fun ω : ℝ ↦ (scale T) ^ 2 * frobTestStat (Δ_hat T ω))
          (gaussianReal 0 1) := fun T ↦ by
      have hc : Continuous (fun ω : ℝ ↦ (scale T) ^ 2 * frobTestStat (Δ_hat T ω)) :=
        continuous_const.mul (((continuous_norm (E := Matrix Unit Unit ℝ)).pow 2).comp
          (continuous_matrix fun _ _ ↦ continuous_const.mul continuous_id))
      exact hc.measurable.aemeasurable
    refine ⟨hmeas_s, (continuous_const.mul (continuous_id.pow 2)).measurable.aemeasurable, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_stat] with T hT
    rw [hT]
  have hne : ∀ q : ℝ, (gaussianReal 0 1).map (fun ω : ℝ ↦ 4 * ω ^ 2) ≠
      TauCeti.Probability.chiSquaredMeasure q := by
    intro q heq
    have hmem_chi :
        (1 / 4 : ℝ) ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure q) := by
      rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
      · rw [TauCeti.Probability.chiSquaredMeasure_of_neg hq_neg]
        exact integrable_zero_measure
      · rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]
        exact Set.mem_univ _
      · rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hq_pos]
        norm_num
    rw [← heq] at hmem_chi
    change Integrable (fun y : ℝ ↦ Real.exp ((1 / 4 : ℝ) * y))
      ((gaussianReal 0 1).map (fun ω : ℝ ↦ 4 * ω ^ 2)) at hmem_chi
    rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hmem_chi
    have hmem_gauss : (1 / 4 : ℝ) ∈
        integrableExpSet (fun ω : ℝ ↦ 4 * ω ^ 2) (gaussianReal 0 1) := hmem_chi
    rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff] at hmem_gauss
    linarith
  exact ⟨hM, hZ_law, hclt, hstat, hne⟩

/-- **Exact weighted chi-squared limit of unstandardized `T T_n`**:
When `scale T • vec(Δ̂_T)` converges in distribution to `Z ~ N(0, SigmaΔ)` (`SigmaΔ.PosSemidef`),
the scaled Frobenius statistic `(scale T)² frobTestStat(Δ̂_T)` converges in distribution to
`‖Z‖²`, whose law is the weighted sum of independent `χ²_1` variables with weights equal to the
eigenvalues of `SigmaΔ`. -/
theorem thm_7_1_unstandardized_weighted_chiSquared {ι n Ω' : Type*} [Fintype n] [DecidableEq n]
    {l : Filter ι} {Ω : ι → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ι) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (scale : ι → ℝ)
    (Δ_hat : (T : ι) → Ω T → Matrix n n ℝ)
    (Z : Ω' → EuclideanSpace ℝ (n × n))
    (hCLT : TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 (scale T • (Δ_hat T ω).vec)) l Z P Q)
    {SigmaΔ : Matrix (n × n) (n × n) ℝ} (hSigma : SigmaΔ.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaΔ) Q) :
    TendstoInDistribution (fun T ω ↦ (scale T) ^ 2 * frobTestStat (Δ_hat T ω))
      l (fun ω' ↦ ‖Z ω'‖ ^ 2) P Q ∧
    HasLaw (fun ω' ↦ ‖Z ω'‖ ^ 2)
      ((Measure.pi fun _ : n × n ↦ gaussianReal 0 1).map
        (fun ξ : n × n → ℝ ↦ ∑ k : n × n, hSigma.isHermitian.eigenvalues k * (ξ k) ^ 2)) Q := by
  have htendsto : TendstoInDistribution (fun T ω ↦ (scale T) ^ 2 * frobTestStat (Δ_hat T ω))
      l (fun ω' ↦ ‖Z ω'‖ ^ 2) P Q := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (n × n) ↦ ‖x‖ ^ 2) := by fun_prop
    simpa only [Function.comp_def, ← frobTestStat_eq_norm_sq_toLp] using
      hCLT.continuous_comp hcont
  refine ⟨htendsto, ?_⟩
  let m := n × n
  let hH : SigmaΔ.IsHermitian := hSigma.isHermitian
  let lam : m → ℝ := hH.eigenvalues
  let U : Matrix m m ℝ := hH.eigenvectorUnitary.1
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  have hspec : U * Matrix.diagonal lam * Uᵀ = SigmaΔ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] at h
    exact h.symm
  have hU_diag : Uᵀ * SigmaΔ * U = Matrix.diagonal lam := by
    rw [← hspec]
    calc
      Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hnorm_U : ∀ x : EuclideanSpace ℝ m, ‖Uᵀ.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hinner : ∑ i : m, (Uᵀ.toEuclideanLin x).ofLp i ^ 2 =
        (Uᵀ *ᵥ x.ofLp) ⬝ᵥ (Uᵀ *ᵥ x.ofLp) := by
      simp [dotProduct, sq, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hmul : U *ᵥ (Uᵀ *ᵥ x.ofLp) = x.ofLp := by
      rw [Matrix.mulVec_mulVec x.ofLp U Uᵀ, hUU, Matrix.one_mulVec]
    rw [hinner, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hmul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  let S_diag : Matrix m m ℝ := Matrix.diagonal (fun k ↦ √(lam k))
  have hlam_nn : ∀ k, 0 ≤ lam k := hSigma.eigenvalues_nonneg
  have hS_cov : S_diag * (1 : Matrix m m ℝ) * S_diagᵀ = Matrix.diagonal lam := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [S_diag, Real.mul_self_sqrt (hlam_nn i)]
    · simp [S_diag, hij]
  have hlaw_diag : (multivariateGaussian 0 (Matrix.diagonal lam)).map
      (fun y : EuclideanSpace ℝ m ↦ ‖y‖ ^ 2) =
      (Measure.pi fun _ : m ↦ gaussianReal 0 1).map
        (fun ξ : m → ℝ ↦ ∑ k : m, lam k * (ξ k) ^ 2) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ m) Matrix.PosSemidef.one S_diag 0
    have h0 : S_diag.toEuclideanLin (0 : EuclideanSpace ℝ m) + 0 = 0 := by simp
    rw [h0, hS_cov] at haff
    rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext ξ
    simp only [Function.comp_apply, add_zero, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (S_diag.toEuclideanLin (WithLp.toLp 2 ξ)) k = √(lam k) * ξ k := by
      simp only [S_diag, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne
        simp [hne.symm]
      · intro hmem
        exact absurd (Finset.mem_univ k) hmem
    rw [hk, mul_pow, Real.sq_sqrt (hlam_nn k)]
  have hlaw_U : (multivariateGaussian 0 SigmaΔ).map (fun x : EuclideanSpace ℝ m ↦ ‖x‖ ^ 2) =
      (Measure.pi fun _ : m ↦ gaussianReal 0 1).map
        (fun ξ : m → ℝ ↦ ∑ k : m, lam k * (ξ k) ^ 2) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ m) hSigma Uᵀ 0
    have h0 : Uᵀ.toEuclideanLin (0 : EuclideanSpace ℝ m) + 0 = 0 := by simp
    rw [h0, Matrix.transpose_transpose, hU_diag] at haff
    rw [← hlaw_diag, ← haff, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp only [Function.comp_apply, add_zero, hnorm_U]
  refine ⟨by fun_prop, ?_⟩
  rw [← hlaw_U, ← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]
  rfl

private lemma exists_inv_continuous_retract {m : Type*} [Fintype m] [DecidableEq m]
    (V₀ : Matrix m m ℝ) (hV₀ : V₀.PosDef) :
    ∃ (r : ℝ) (Ψ : (m → m → ℝ) → Matrix m m ℝ),
      0 < r ∧ Continuous Ψ ∧ Ψ (Matrix.of.symm V₀) = V₀⁻¹ ∧
      ∀ V : Matrix m m ℝ, dist (Matrix.of.symm V) (Matrix.of.symm V₀) ≤ r →
        Ψ (Matrix.of.symm V) = V⁻¹ := by
  let X₀ : m → m → ℝ := Matrix.of.symm V₀
  have hof_X₀ : Matrix.of X₀ = V₀ := Matrix.of.apply_symm_apply V₀
  have hof_cont : Continuous (Matrix.of : (m → m → ℝ) → Matrix m m ℝ) :=
    continuous_matrix fun i j ↦ continuous_apply_apply i j
  have hV₀_det : (Matrix.of X₀).det ≠ 0 := by
    rw [hof_X₀]
    exact hV₀.det_pos.ne'
  have hdet_cont : Continuous (fun X : m → m → ℝ ↦ (Matrix.of X).det) :=
    hof_cont.matrix_det
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hdet_cont.continuousAt
    |(Matrix.of X₀).det| (abs_pos.mpr hV₀_det)
  let r : ℝ := r₁ / 2
  have hr_pos : 0 < r := half_pos hr₁_pos
  have hdet_ball : ∀ X : m → m → ℝ, dist X X₀ ≤ r → (Matrix.of X).det ≠ 0 := by
    intro X hX h0
    have hlt := hr₁ (lt_of_le_of_lt hX (half_lt_self hr₁_pos))
    simp only [h0, dist_zero_left, Real.norm_eq_abs] at hlt
    exact lt_irrefl _ hlt
  let retract : (m → m → ℝ) → (m → m → ℝ) :=
    fun X ↦ X₀ + min 1 (r / max ‖X - X₀‖ r) • (X - X₀)
  have hscalar_cont : Continuous (fun X : m → m → ℝ ↦ min 1 (r / max ‖X - X₀‖ r)) :=
    continuous_const.min
      (continuous_const.div ((continuous_id.sub continuous_const).norm.max continuous_const)
        fun X ↦ (lt_of_lt_of_le hr_pos (le_max_right _ _)).ne')
  have hretract_cont : Continuous retract :=
    continuous_const.add (hscalar_cont.smul (continuous_id.sub continuous_const))
  have hretract_ball : ∀ X, dist (retract X) X₀ ≤ r := by
    intro X
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_min zero_le_one (by positivity))]
    by_cases hX : ‖X - X₀‖ ≤ r
    · exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans hX
    · push Not at hX
      have hmax : max ‖X - X₀‖ r = ‖X - X₀‖ := max_eq_left hX.le
      calc
        min 1 (r / max ‖X - X₀‖ r) * ‖X - X₀‖
            ≤ (r / max ‖X - X₀‖ r) * ‖X - X₀‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = (r / ‖X - X₀‖) * ‖X - X₀‖ := by rw [hmax]
        _ = r := div_mul_cancel₀ r (lt_trans hr_pos hX).ne'
  have hretract_eq : ∀ X, dist X X₀ ≤ r → retract X = X := by
    intro X hX
    have hmax : max ‖X - X₀‖ r = r := max_eq_right (dist_eq_norm X X₀ ▸ hX)
    simp [retract, hmax, div_self hr_pos.ne']
  have hof_retract_cont : Continuous (fun X ↦ Matrix.of (retract X)) :=
    hof_cont.comp hretract_cont
  let Ψ : (m → m → ℝ) → Matrix m m ℝ := fun X ↦ (Matrix.of (retract X))⁻¹
  have hΨ_cont : Continuous Ψ := by
    rw [continuous_iff_continuousAt]
    intro X
    exact ContinuousAt.matrix_inv hof_retract_cont.continuousAt
      (hdet_ball (retract X) (hretract_ball X))
  have hΨ_V₀ : Ψ (Matrix.of.symm V₀) = V₀⁻¹ := by
    have h0 : retract X₀ = X₀ := hretract_eq X₀ (by simp [hr_pos.le])
    dsimp only [Ψ]
    change (Matrix.of (retract X₀))⁻¹ = V₀⁻¹
    rw [h0, hof_X₀]
  refine ⟨r, Ψ, hr_pos, hΨ_cont, hΨ_V₀, fun V hV ↦ ?_⟩
  have hV_eq : retract (Matrix.of.symm V) = Matrix.of.symm V := hretract_eq _ hV
  dsimp only [Ψ]
  rw [hV_eq, Matrix.of.apply_symm_apply]

private lemma dist_pi_of_symm_le_frobenius_norm {m : Type*} [Fintype m]
    (X Y : Matrix m m ℝ) :
    dist (Matrix.of.symm X) (Matrix.of.symm Y) ≤ ‖X - Y‖ := by
  rw [dist_pi_le_iff (norm_nonneg (X - Y))]
  intro i
  rw [dist_pi_le_iff (norm_nonneg (X - Y))]
  intro j
  rw [Real.dist_eq]
  change |X i j - Y i j| ≤ ‖X - Y‖
  rw [← Matrix.sub_apply]
  refine le_of_sq_le_sq ?_ (norm_nonneg (X - Y))
  rw [Matrix.frobenius_norm_sq_eq_sum_sq]
  have h1 : |(X - Y) i j| ^ 2 ≤ ∑ j' : m, |(X - Y) i j'| ^ 2 :=
    Finset.single_le_sum (f := fun j' ↦ |(X - Y) i j'| ^ 2)
      (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j' : m, |(X - Y) i j'| ^ 2 ≤ ∑ i' : m, ∑ j' : m, |(X - Y) i' j'| ^ 2 :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j' : m, |(X - Y) i' j'| ^ 2)
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [sq_abs] using h1.trans h2

private lemma continuous_finset_sum' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hb ih =>
    have h_eq : (fun a ↦ ∑ x ∈ insert b s, f x a) = fun a ↦ f b a + ∑ x ∈ s, f x a := by
      funext a; exact Finset.sum_insert hb
    rw [h_eq]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma aemeasurable_quad_form {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω}
    (V : Ω → Matrix m m ℝ) (X : Ω → EuclideanSpace ℝ m)
    (hV : AEMeasurable V P) (hX : AEMeasurable X P) :
    AEMeasurable (fun ω ↦ ⟪X ω, (V ω)⁻¹.toEuclideanLin (X ω)⟫_ℝ) P := by
  have hinv_meas : Measurable (fun M : Matrix m m ℝ ↦ M⁻¹) := by
    rw [Matrix.measurable_iff]
    intro i j
    have h_eq : (fun M : Matrix m m ℝ ↦ M⁻¹ i j) = fun M ↦ (M.det)⁻¹ * M.adjugate i j := by
      funext M
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [h_eq]
    exact (continuous_id.matrix_det.measurable.inv).mul
      (continuous_id.matrix_adjugate.matrix_elem i j).measurable
  let eval_quad : (m → m → ℝ) × EuclideanSpace ℝ m → ℝ :=
    fun q ↦ ∑ i : m, (∑ j : m, q.1 i j * q.2.ofLp j) * q.2.ofLp i
  have heval_cont : Continuous eval_quad := by
    have hcoord : ∀ k : m, Continuous (fun q : (m → m → ℝ) × EuclideanSpace ℝ m ↦ q.2.ofLp k) :=
      fun k ↦ (continuous_apply k).comp ((EuclideanSpace.equiv m ℝ).continuous.comp continuous_snd)
    have hmentry : ∀ i j : m, Continuous (fun q : (m → m → ℝ) × EuclideanSpace ℝ m ↦ q.1 i j) :=
      fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    refine continuous_finset_sum' Finset.univ _ fun i _ ↦ ?_
    have hrow : Continuous (fun q : (m → m → ℝ) × EuclideanSpace ℝ m ↦
        ∑ j : m, q.1 i j * q.2.ofLp j) :=
      continuous_finset_sum' Finset.univ _ fun j _ ↦ (hmentry i j).mul (hcoord j)
    exact hrow.mul (hcoord i)
  have hof_symm_meas : Measurable (fun M : Matrix m m ℝ ↦ Matrix.of.symm M) :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j).measurable
  have heq : ∀ ω, ⟪X ω, (V ω)⁻¹.toEuclideanLin (X ω)⟫_ℝ =
      eval_quad (Matrix.of.symm (V ω)⁻¹, X ω) := by
    intro ω
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp_rw [heq]
  exact heval_cont.measurable.comp_aemeasurable
    ((hof_symm_meas.comp hinv_meas).comp_aemeasurable hV |>.prodMk hX)

/-- **Studentized Wald test chi-squared limit**:
When `V₀` is positive definite, `V̂_T → V₀` in probability, and `scale T • vec(Δ̂_T)` converges
in distribution to `N(0, V₀)`, the Studentized Wald test statistic
`(scale T)² waldTestStat(V̂_T, Δ̂_T) = (scale T)² vec(Δ̂_T)ᵀ V̂_T⁻¹ vec(Δ̂_T)` converges in
distribution to `chiSquaredMeasure (Fintype.card (n × n))`. -/
theorem thm_7_1_wald_chiSquared {ι n Ω' : Type*} [Fintype n] [DecidableEq n]
    {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ι) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (scale : ι → ℝ)
    (Δ_hat : (T : ι) → Ω T → Matrix n n ℝ)
    (V_hat : (T : ι) → Ω T → Matrix (n × n) (n × n) ℝ)
    {V₀ : Matrix (n × n) (n × n) ℝ} (hV₀ : V₀.PosDef)
    (Z : Ω' → EuclideanSpace ℝ (n × n))
    (hV_meas : ∀ T, AEMeasurable (V_hat T) (P T))
    (hV_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖V_hat T ω - V₀‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 (scale T • (Δ_hat T ω).vec)) l Z P Q)
    (hZ : HasLaw Z (multivariateGaussian 0 V₀) Q) :
    ∃ W_lim : Ω' → ℝ,
      TendstoInDistribution (fun T ω ↦ (scale T) ^ 2 * waldTestStat (V_hat T ω) (Δ_hat T ω))
        l W_lim P Q ∧
      HasLaw W_lim (TauCeti.Probability.chiSquaredMeasure (Fintype.card (n × n))) Q := by
  let m := n × n
  obtain ⟨r, Ψ, hr_pos, hΨ_cont, hΨ_V₀, hΨ_ball⟩ := exists_inv_continuous_retract V₀ hV₀
  let g_map : EuclideanSpace ℝ m × (m → m → ℝ) → ℝ :=
    fun p ↦ ⟪p.1, (Ψ p.2).toEuclideanLin p.1⟫_ℝ
  have hg_cont : Continuous g_map := by
    have hlin : Continuous (fun p : EuclideanSpace ℝ m × (m → m → ℝ) ↦
        (Ψ p.2).toEuclideanLin p.1) := by
      change Continuous (fun p : EuclideanSpace ℝ m × (m → m → ℝ) ↦
        (EuclideanSpace.equiv m ℝ).symm ((Ψ p.2) *ᵥ (EuclideanSpace.equiv m ℝ p.1)))
      exact (EuclideanSpace.equiv m ℝ).symm.continuous.comp
        ((hΨ_cont.comp continuous_snd).matrix_mulVec
          ((EuclideanSpace.equiv m ℝ).continuous.comp continuous_fst))
    exact continuous_fst.inner hlin
  have hVhat_meas : ∀ T, AEMeasurable (fun ω ↦ Matrix.of.symm (V_hat T ω)) (P T) := by
    intro T
    have hc : Continuous (fun V : Matrix m m ℝ ↦ Matrix.of.symm V) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j
    exact hc.measurable.comp_aemeasurable (hV_meas T)
  have hVhat_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real
      {ω | η ≤ dist (Matrix.of.symm (V_hat T ω)) (Matrix.of.symm V₀)}) l (𝓝 0) := by
    intro η hη
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono ?_)
      (hV_conv η hη)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (dist_pi_of_symm_le_frobenius_norm (V_hat T ω) V₀)
  have hslutsky : TendstoInDistribution
      (fun T ω ↦ g_map (WithLp.toLp 2 (scale T • (Δ_hat T ω).vec),
        Matrix.of.symm (V_hat T ω)))
      l (fun ω' ↦ ProbabilityTheory.mahalanobisForm V₀ (Z ω')) P Q := by
    have h := hCLT.continuous_comp_prodMk_of_tendsto_measure_dist_ge hg_cont hVhat_meas hVhat_conv
    have h_eq : ∀ ω', g_map (Z ω', Matrix.of.symm V₀) =
        ProbabilityTheory.mahalanobisForm V₀ (Z ω') := by
      intro ω'
      dsimp only [g_map]
      rw [hΨ_V₀, ProbabilityTheory.mahalanobisForm_def]
    simpa only [h_eq] using h
  have hstat_eq : ∀ T ω, (scale T) ^ 2 * waldTestStat (V_hat T ω) (Δ_hat T ω) =
      ⟪WithLp.toLp 2 (scale T • (Δ_hat T ω).vec),
        (V_hat T ω)⁻¹.toEuclideanLin (WithLp.toLp 2 (scale T • (Δ_hat T ω).vec))⟫_ℝ := by
    intro T ω
    rw [waldTestStat_def, ← ProbabilityTheory.mahalanobisForm_smul,
      ProbabilityTheory.mahalanobisForm_def]
    rfl
  have hstat_meas : ∀ T,
      AEMeasurable (fun ω ↦ (scale T) ^ 2 * waldTestStat (V_hat T ω) (Δ_hat T ω)) (P T) := by
    intro T
    simp_rw [hstat_eq]
    exact aemeasurable_quad_form (V_hat T) _ (hV_meas T) (hCLT.forall_aemeasurable T)
  have hpert : TendstoInDistribution
      (fun T ω ↦ (scale T) ^ 2 * waldTestStat (V_hat T ω) (Δ_hat T ω))
      l (fun ω' ↦ ProbabilityTheory.mahalanobisForm V₀ (Z ω')) P Q := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hslutsky hstat_meas fun ε hε ↦ ?_
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono ?_)
      (hVhat_conv r hr_pos)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hΨ_eq : Ψ (Matrix.of.symm (V_hat T ω)) = (V_hat T ω)⁻¹ := hΨ_ball (V_hat T ω) hlt.le
    have hmatch : (scale T) ^ 2 * waldTestStat (V_hat T ω) (Δ_hat T ω) =
        g_map (WithLp.toLp 2 (scale T • (Δ_hat T ω).vec), Matrix.of.symm (V_hat T ω)) := by
      rw [hstat_eq]
      dsimp only [g_map]
      rw [hΨ_eq]
    rw [hmatch, dist_self] at hω
    linarith
  exact ⟨fun ω' ↦ ProbabilityTheory.mahalanobisForm V₀ (Z ω'), hpert,
    ProbabilityTheory.hasLaw_mahalanobisForm_multivariateGaussian_zero hV₀ hZ⟩

end NullDistribution

/-! ### Section 7.5: Consistency and Power Counterexamples and Sharp Repairs (Theorem 7.2) -/

section TestConsistency

private lemma norm_one_unit_frob : ‖(1 : Matrix Unit Unit ℝ)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_sq]
  simp

/-- **Unscaled Frobenius test statistic converges to a finite constant**:
On `n = Unit` with `δ = 1`, `D_f = 1`, `Γ₀ = 1`, `A = 1`, and `Γ₁ = 1`, we have
`‖A‖_F = 1 > 1/2 > 0` and `Δ = 1`, so `T_n = ‖Δ̂‖_F²` converges to `1` rather than diverging to
`+∞`. -/
theorem thm_7_2_counterexample_unscaled_bounded :
    let δ : ℝ := 1
    let D_f : Matrix Unit Unit ℝ := 1
    let A : Matrix Unit Unit ℝ := 1
    let Γ₀ : Matrix Unit Unit ℝ := 1
    let Γ₁ : Matrix Unit Unit ℝ := 1
    let c : ℝ := 1 / 2
    let Δ_hat : ℕ → Unit → Matrix Unit Unit ℝ := fun _ _ ↦ 1
    popMoment δ D_f Γ₀ Γ₁ A = 0 ∧
      0 < c ∧ c < ‖A‖ ∧
      (∀ T : ℕ, frobTestStat (Δ_hat T ()) = 1) ∧
      Tendsto (fun T : ℕ ↦ frobTestStat (Δ_hat T ())) atTop (𝓝 1) ∧
      ¬ Tendsto (fun T : ℕ ↦ frobTestStat (Δ_hat T ())) atTop atTop := by
  dsimp only
  have hM : popMoment 1 (1 : Matrix Unit Unit ℝ) 1 1 1 = 0 := by
    rw [popMoment_def, effectiveOperator_def]
    simp
  have hfrob : ∀ T : ℕ, frobTestStat ((fun _ _ ↦ (1 : Matrix Unit Unit ℝ)) T ()) = 1 := by
    intro T
    rw [frobTestStat_def, norm_one_unit_frob]
    norm_num
  refine ⟨hM, by norm_num, by rw [norm_one_unit_frob]; norm_num, hfrob, ?_, ?_⟩
  · rw [funext hfrob]
    exact tendsto_const_nhds
  · intro htop
    obtain ⟨T, hT⟩ := (tendsto_atTop.mp htop 2).exists
    rw [hfrob T] at hT
    linarith

/-- **Singular `D_f` annihilates the deviation matrix under `H₁`**:
On `n = Unit` with `δ = 1`, `D_f = 0`, `Γ₀ = 1`, `A = 1`, and `Γ₁ = 0`, we have
`‖A‖_F = 1 > 1/2 > 0`, yet `Δ = A D_f Γ₀ = 0`, so even the scaled statistic `T · T_n` vanishes
identically. -/
theorem thm_7_2_counterexample_singular_Df :
    let δ : ℝ := 1
    let D_f : Matrix Unit Unit ℝ := 0
    let A : Matrix Unit Unit ℝ := 1
    let Γ₀ : Matrix Unit Unit ℝ := 1
    let Γ₁ : Matrix Unit Unit ℝ := 0
    let c : ℝ := 1 / 2
    let Δ_hat : ℕ → Unit → Matrix Unit Unit ℝ := fun _ _ ↦ 0
    popMoment δ D_f Γ₀ Γ₁ A = 0 ∧
      0 < c ∧ c < ‖A‖ ∧
      deviationMatrix δ Γ₀ Γ₁ = 0 ∧
      (∀ T : ℕ, (T : ℝ) * frobTestStat (Δ_hat T ()) = 0) ∧
      ¬ Tendsto (fun T : ℕ ↦ (T : ℝ) * frobTestStat (Δ_hat T ())) atTop atTop := by
  dsimp only
  have hM : popMoment 1 (0 : Matrix Unit Unit ℝ) 1 0 1 = 0 := by
    rw [popMoment_def, effectiveOperator_def]
    simp
  have hΔ : deviationMatrix 1 (1 : Matrix Unit Unit ℝ) 0 = 0 := by
    rw [deviationMatrix_def]
    simp
  have hzero : ∀ T : ℕ, (T : ℝ) * frobTestStat ((fun _ _ ↦ (0 : Matrix Unit Unit ℝ)) T ()) = 0 := by
    intro T
    rw [frobTestStat_def, norm_zero]
    ring
  refine ⟨hM, by norm_num, by rw [norm_one_unit_frob]; norm_num, hΔ, hzero, ?_⟩
  intro htop
  obtain ⟨T, hT⟩ := (tendsto_atTop.mp htop 1).exists
  rw [hzero T] at hT
  linarith

/-- Consistency in probability of sample covariances `Γ̂₀ → Γ₀` and `Γ̂₁ → Γ₁` implies consistency
in probability of `Δ̂ = Γ̂₁ - (1 - δ) Γ̂₀` toward `Δ = Γ₁ - (1 - δ) Γ₀`. -/
theorem tendsto_deviationMatrix_inProb {ι n : Type*} [Fintype n] [DecidableEq n]
    {l : Filter ι} {Ω : ι → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ι) → Measure (Ω T)} [∀ T, IsFiniteMeasure (P T)]
    (δ : ℝ) (Γ₀ Γ₁ : Matrix n n ℝ)
    (Γ₀_hat Γ₁_hat : (T : ι) → Ω T → Matrix n n ℝ)
    (hΓ₀_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖}) l (𝓝 0))
    (hΓ₁_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖Γ₁_hat T ω - Γ₁‖}) l (𝓝 0)) :
    ∀ η > 0, Tendsto (fun T ↦ (P T).real
      {ω | η ≤ ‖deviationMatrix δ (Γ₀_hat T ω) (Γ₁_hat T ω) - deviationMatrix δ Γ₀ Γ₁‖})
      l (𝓝 0) := by
  intro η hη
  let c : ℝ := |1 - δ| + 1
  have hc_pos : 0 < c := by positivity
  have hη₁ : 0 < η / 2 := half_pos hη
  have hη₀ : 0 < (η / 2) / c := div_pos hη₁ hc_pos
  have hsum : Tendsto (fun T ↦
      (P T).real {ω | η / 2 ≤ ‖Γ₁_hat T ω - Γ₁‖} +
        (P T).real {ω | (η / 2) / c ≤ ‖Γ₀_hat T ω - Γ₀‖}) l (𝓝 0) := by
    simpa only [add_zero] using (hΓ₁_conv (η / 2) hη₁).add (hΓ₀_conv ((η / 2) / c) hη₀)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hlt
  rcases hlt with ⟨h1, h0⟩
  have hdiff : deviationMatrix δ (Γ₀_hat T ω) (Γ₁_hat T ω) - deviationMatrix δ Γ₀ Γ₁ =
      (Γ₁_hat T ω - Γ₁) - (1 - δ) • (Γ₀_hat T ω - Γ₀) := by
    simp only [deviationMatrix_def, smul_sub]
    abel
  have hnorm : ‖deviationMatrix δ (Γ₀_hat T ω) (Γ₁_hat T ω) - deviationMatrix δ Γ₀ Γ₁‖ ≤
      ‖Γ₁_hat T ω - Γ₁‖ + |1 - δ| * ‖Γ₀_hat T ω - Γ₀‖ := by
    rw [hdiff]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
  have hmul : |1 - δ| * ‖Γ₀_hat T ω - Γ₀‖ < η / 2 := by
    calc
      |1 - δ| * ‖Γ₀_hat T ω - Γ₀‖ ≤ c * ‖Γ₀_hat T ω - Γ₀‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < c * ((η / 2) / c) := mul_lt_mul_of_pos_left h0 hc_pos
      _ = η / 2 := mul_div_cancel₀ (η / 2) hc_pos.ne'
  linarith

/-- **Frobenius test limit and diverging scaled power under `H₁`**:
When `D_f` and `Γ₀` are invertible, `Γ₁ = [(1 - δ) I + A D_f] Γ₀`, `A ≠ 0`, and `Δ̂_T → Δ` in
probability, we have `0 < ‖Δ‖_F`, `T_n = ‖Δ̂_T‖_F² → ‖Δ‖_F²` in probability, and for every
diverging scale `scaleSq T → +∞` (such as `scaleSq T = T`) and threshold `M`,
`P(scaleSq T · T_n ≥ M) → 1`. -/
theorem thm_7_2_frob_limit_and_divergence {ι n : Type*} [Fintype n] [DecidableEq n]
    {l : Filter ι} {Ω : ι → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ι) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    (δ : ℝ) {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀)
    (Γ₁ A : Matrix n n ℝ) (hM : popMoment δ D_f Γ₀ Γ₁ A = 0) (hA : A ≠ 0)
    (scaleSq : ι → ℝ) (hscale : Tendsto scaleSq l atTop)
    (Δ_hat : (T : ι) → Ω T → Matrix n n ℝ)
    (hΔ_meas : ∀ T, AEMeasurable (Δ_hat T) (P T))
    (hΔ_conv : ∀ η > 0, Tendsto (fun T ↦
      (P T).real {ω | η ≤ ‖Δ_hat T ω - deviationMatrix δ Γ₀ Γ₁‖}) l (𝓝 0)) :
    let Δ := deviationMatrix δ Γ₀ Γ₁
    0 < ‖Δ‖ ∧
      (∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |frobTestStat (Δ_hat T ω) - ‖Δ‖ ^ 2|})
        l (𝓝 0)) ∧
      (∀ M : ℝ, Tendsto (fun T ↦
        (P T).real {ω | M ≤ scaleSq T * frobTestStat (Δ_hat T ω)}) l (𝓝 1)) := by
  dsimp only
  let Δ := deviationMatrix δ Γ₀ Γ₁
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    exact hA ((deviationMatrix_eq_zero_iff δ hDf hΓ₀ Γ₁ A hM).mp h0)
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ_ne
  refine ⟨hΔ_pos, ?_, ?_⟩
  · intro η hη
    let C : ℝ := 2 * ‖Δ‖ + 1
    have hC_pos : 0 < C := by positivity
    let η' : ℝ := min 1 (η / C)
    have hη'_pos : 0 < η' := lt_min zero_lt_one (div_pos hη hC_pos)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono ?_)
      (hΔ_conv η' hη'_pos)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    change ‖Δ_hat T ω - Δ‖ < η' at hlt
    have hdiff_abs : |‖Δ_hat T ω‖ - ‖Δ‖| ≤ ‖Δ_hat T ω - Δ‖ := abs_norm_sub_norm_le _ _
    have hsum_norm : ‖Δ_hat T ω‖ + ‖Δ‖ ≤ C := by
      have h1 : ‖Δ_hat T ω‖ ≤ ‖Δ‖ + ‖Δ_hat T ω - Δ‖ := by
        have h := norm_add_le (Δ_hat T ω - Δ) Δ
        rw [sub_add_cancel, add_comm] at h
        exact h
      have h2 : ‖Δ_hat T ω - Δ‖ ≤ 1 := hlt.le.trans (min_le_left _ _)
      dsimp only [C]
      linarith
    have hsq_diff : |frobTestStat (Δ_hat T ω) - ‖Δ‖ ^ 2| ≤ C * ‖Δ_hat T ω - Δ‖ := by
      rw [frobTestStat_def, sq_sub_sq, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) hΔ_pos.le)]
      exact mul_le_mul hsum_norm hdiff_abs (abs_nonneg _) hC_pos.le
    have hlt_η : C * ‖Δ_hat T ω - Δ‖ < η :=
      (mul_lt_mul_of_pos_left hlt hC_pos).trans_le
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq
          (mul_div_cancel₀ η hC_pos.ne'))
    linarith
  · intro M
    let r : ℝ := ‖Δ‖ / 2
    have hr_pos : 0 < r := half_pos hΔ_pos
    let c₀ : ℝ := r ^ 2
    have hc₀_pos : 0 < c₀ := sq_pos_of_pos hr_pos
    have hcont_frob : Continuous (frobTestStat : Matrix n n ℝ → ℝ) := continuous_norm.pow 2
    have hcompl_conv : Tendsto (fun T ↦
        (P T).real ({ω | M ≤ scaleSq T * frobTestStat (Δ_hat T ω)}ᶜ)) l (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hΔ_conv r hr_pos)
      filter_upwards [(tendsto_atTop.mp hscale (max 1 (M / c₀)))] with T hT
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      by_contra! hlt
      change ‖Δ_hat T ω - Δ‖ < r at hlt
      have hnorm_ge : r ≤ ‖Δ_hat T ω‖ := by
        have htri : ‖Δ‖ ≤ ‖Δ_hat T ω‖ + ‖Δ_hat T ω - Δ‖ := by
          simpa only [sub_sub_cancel] using norm_sub_le (Δ_hat T ω) (Δ_hat T ω - Δ)
        dsimp only [r] at hlt ⊢
        linarith
      have hfrob_ge : c₀ ≤ frobTestStat (Δ_hat T ω) := by
        rw [frobTestStat_def]
        exact pow_le_pow_left₀ hr_pos.le hnorm_ge 2
      have hprod_ge : M ≤ scaleSq T * frobTestStat (Δ_hat T ω) :=
        ((div_le_iff₀ hc₀_pos).mp ((le_max_right _ _).trans hT)).trans
          (mul_le_mul_of_nonneg_left hfrob_ge
            (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)).le)
      linarith
    have hlim : Tendsto (fun T ↦
        1 - (P T).real ({ω | M ≤ scaleSq T * frobTestStat (Δ_hat T ω)}ᶜ)) l (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hcompl_conv
    refine hlim.congr fun T ↦ ?_
    have hmeas : AEMeasurable (fun ω ↦ scaleSq T * frobTestStat (Δ_hat T ω)) (P T) :=
      aemeasurable_const.mul (hcont_frob.measurable.comp_aemeasurable (hΔ_meas T))
    have hnull : NullMeasurableSet {ω | M ≤ scaleSq T * frobTestStat (Δ_hat T ω)} (P T) :=
      nullMeasurableSet_le aemeasurable_const hmeas
    have hadd := measureReal_add_measureReal_compl₀ hnull
    rw [probReal_univ] at hadd
    linarith

/-- **Diverging power of the Studentized Wald test under `H₁`**:
Under the hypotheses of `thm_7_2_frob_limit_and_divergence`, if `V₀` is positive definite and
`V̂_T → V₀` in probability, then for every `scaleSq T → +∞` and every threshold `M`,
`P(scaleSq T · waldTestStat(V̂_T, Δ̂_T) ≥ M) → 1`. -/
theorem thm_7_2_wald_divergence {ι n : Type*} [Fintype n] [DecidableEq n]
    {l : Filter ι} {Ω : ι → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ι) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    (δ : ℝ) {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀)
    (Γ₁ A : Matrix n n ℝ) (hM : popMoment δ D_f Γ₀ Γ₁ A = 0) (hA : A ≠ 0)
    {V₀ : Matrix (n × n) (n × n) ℝ} (hV₀ : V₀.PosDef)
    (scaleSq : ι → ℝ) (hscale : Tendsto scaleSq l atTop)
    (Δ_hat : (T : ι) → Ω T → Matrix n n ℝ)
    (V_hat : (T : ι) → Ω T → Matrix (n × n) (n × n) ℝ)
    (hΔ_meas : ∀ T, AEMeasurable (Δ_hat T) (P T))
    (hV_meas : ∀ T, AEMeasurable (V_hat T) (P T))
    (hΔ_conv : ∀ η > 0, Tendsto (fun T ↦
      (P T).real {ω | η ≤ ‖Δ_hat T ω - deviationMatrix δ Γ₀ Γ₁‖}) l (𝓝 0))
    (hV_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖V_hat T ω - V₀‖}) l (𝓝 0)) :
    ∀ M : ℝ, Tendsto (fun T ↦
      (P T).real {ω | M ≤ scaleSq T * waldTestStat (V_hat T ω) (Δ_hat T ω)}) l (𝓝 1) := by
  intro M
  let m := n × n
  let Δ := deviationMatrix δ Γ₀ Γ₁
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    exact hA ((deviationMatrix_eq_zero_iff δ hDf hΓ₀ Γ₁ A hM).mp h0)
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ_ne
  obtain ⟨r_v, Ψ, hr_v_pos, hΨ_cont, hΨ_V₀, hΨ_ball⟩ := exists_inv_continuous_retract V₀ hV₀
  obtain ⟨c_lo, _, hc_lo_pos, _, hV₀_bound⟩ := exists_pos_bounds_weightedVecNormSq hV₀.inv
  obtain ⟨r_cont, hr_cont_pos, hr_cont⟩ := Metric.continuousAt_iff.mp
    (hΨ_cont.continuousAt (x := Matrix.of.symm V₀)) (c_lo / 2) (half_pos hc_lo_pos)
  let r_Δ : ℝ := ‖Δ‖ / 2
  have hr_Δ_pos : 0 < r_Δ := half_pos hΔ_pos
  let η_v : ℝ := min r_v (r_cont / 2)
  have hη_v_pos : 0 < η_v := lt_min hr_v_pos (half_pos hr_cont_pos)
  let c₀ : ℝ := (c_lo / 2) * r_Δ ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hcompl_conv : Tendsto (fun T ↦
      (P T).real ({ω | M ≤ scaleSq T * waldTestStat (V_hat T ω) (Δ_hat T ω)}ᶜ)) l (𝓝 0) := by
    have hsum : Tendsto (fun T ↦
        (P T).real {ω | r_Δ ≤ ‖Δ_hat T ω - Δ‖} +
          (P T).real {ω | η_v ≤ ‖V_hat T ω - V₀‖}) l (𝓝 0) := by
      simpa only [add_zero] using (hΔ_conv r_Δ hr_Δ_pos).add (hV_conv η_v hη_v_pos)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
    filter_upwards [(tendsto_atTop.mp hscale (max 1 (M / c₀)))] with T hT
    refine (measureReal_mono (s₂ := {ω | r_Δ ≤ ‖Δ_hat T ω - Δ‖} ∪
      {ω | η_v ≤ ‖V_hat T ω - V₀‖}) fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_le] at hω ⊢
    by_contra! hlt
    rcases hlt with ⟨hΔ_lt, hV_lt⟩
    have hnorm_ge : r_Δ ≤ ‖Δ_hat T ω‖ := by
      have htri : ‖Δ‖ ≤ ‖Δ_hat T ω‖ + ‖Δ_hat T ω - Δ‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (Δ_hat T ω) (Δ_hat T ω - Δ)
      dsimp only [r_Δ] at hΔ_lt ⊢
      linarith
    have hdist_le : dist (Matrix.of.symm (V_hat T ω)) (Matrix.of.symm V₀) ≤ ‖V_hat T ω - V₀‖ :=
      dist_pi_of_symm_le_frobenius_norm (V_hat T ω) V₀
    have hV_ball : dist (Matrix.of.symm (V_hat T ω)) (Matrix.of.symm V₀) ≤ r_v :=
      hdist_le.trans (hV_lt.le.trans (min_le_left _ _))
    have hV_cont_lt : dist (Matrix.of.symm (V_hat T ω)) (Matrix.of.symm V₀) < r_cont :=
      hdist_le.trans_lt (hV_lt.trans_le ((min_le_right _ _).trans (half_lt_self hr_cont_pos).le))
    have hΨ_eq : Ψ (Matrix.of.symm (V_hat T ω)) = (V_hat T ω)⁻¹ := hΨ_ball (V_hat T ω) hV_ball
    have hinv_diff_lt : ‖(V_hat T ω)⁻¹ - V₀⁻¹‖ < c_lo / 2 := by
      have hd := hr_cont hV_cont_lt
      rwa [hΨ_eq, hΨ_V₀, dist_eq_norm] at hd
    let x : EuclideanSpace ℝ m := WithLp.toLp 2 (Δ_hat T ω).vec
    have hx_norm : ‖x‖ = ‖Δ_hat T ω‖ := norm_toLp_vec_eq_frobenius (Δ_hat T ω)
    have hlow_V₀ : c_lo * ‖Δ_hat T ω‖ ^ 2 ≤ waldTestStat V₀ (Δ_hat T ω) := by
      have h_eq : waldTestStat V₀ (Δ_hat T ω) = weightedVecNormSq V₀⁻¹ (Δ_hat T ω) := by
        rw [waldTestStat_def, ProbabilityTheory.mahalanobisForm_def,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        rfl
      rw [h_eq]
      exact (hV₀_bound (Δ_hat T ω)).1
    have hdiff_wald : |waldTestStat (V_hat T ω) (Δ_hat T ω) - waldTestStat V₀ (Δ_hat T ω)| ≤
        ‖(V_hat T ω)⁻¹ - V₀⁻¹‖ * ‖Δ_hat T ω‖ ^ 2 := by
      rw [waldTestStat_def, waldTestStat_def, ProbabilityTheory.mahalanobisForm_def,
        ProbabilityTheory.mahalanobisForm_def]
      have hsub_inner : ⟪x, (V_hat T ω)⁻¹.toEuclideanLin x⟫_ℝ - ⟪x, V₀⁻¹.toEuclideanLin x⟫_ℝ =
          ⟪x, ((V_hat T ω)⁻¹ - V₀⁻¹).toEuclideanLin x⟫_ℝ := by
        rw [← inner_sub_right]
        congr 1
        ext i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hsub_inner]
      calc
        |⟪x, ((V_hat T ω)⁻¹ - V₀⁻¹).toEuclideanLin x⟫_ℝ|
            ≤ ‖x‖ * ‖((V_hat T ω)⁻¹ - V₀⁻¹).toEuclideanLin x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖(V_hat T ω)⁻¹ - V₀⁻¹‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left
                (Matrix.norm_toEuclideanLin_le_frobenius_mul ((V_hat T ω)⁻¹ - V₀⁻¹) x)
                (norm_nonneg x)
        _ = ‖(V_hat T ω)⁻¹ - V₀⁻¹‖ * ‖Δ_hat T ω‖ ^ 2 := by
              rw [hx_norm]
              ring
    have hwald_ge : c₀ ≤ waldTestStat (V_hat T ω) (Δ_hat T ω) := by
      have h1 : (c_lo / 2) * ‖Δ_hat T ω‖ ^ 2 ≤ waldTestStat (V_hat T ω) (Δ_hat T ω) := by
        have hmul : ‖(V_hat T ω)⁻¹ - V₀⁻¹‖ * ‖Δ_hat T ω‖ ^ 2 ≤ (c_lo / 2) * ‖Δ_hat T ω‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_diff_lt.le (sq_nonneg _)
        have habs := abs_sub_le_iff.mp hdiff_wald
        linarith
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_Δ_pos.le hnorm_ge 2)
        (by positivity)).trans h1
    have hprod_ge : M ≤ scaleSq T * waldTestStat (V_hat T ω) (Δ_hat T ω) :=
      ((div_le_iff₀ hc₀_pos).mp ((le_max_right _ _).trans hT)).trans
        (mul_le_mul_of_nonneg_left hwald_ge
          (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)).le)
    linarith
  have hlim : Tendsto (fun T ↦
      1 - (P T).real ({ω | M ≤ scaleSq T * waldTestStat (V_hat T ω) (Δ_hat T ω)}ᶜ)) l (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hcompl_conv
  refine hlim.congr fun T ↦ ?_
  have hwald_eq : ∀ ω, waldTestStat (V_hat T ω) (Δ_hat T ω) =
      ⟪WithLp.toLp 2 (Δ_hat T ω).vec,
        (V_hat T ω)⁻¹.toEuclideanLin (WithLp.toLp 2 (Δ_hat T ω).vec)⟫_ℝ := fun ω ↦ by
    rw [waldTestStat_def, ProbabilityTheory.mahalanobisForm_def]
  have hmeas : AEMeasurable (fun ω ↦ scaleSq T * waldTestStat (V_hat T ω) (Δ_hat T ω)) (P T) := by
    simp_rw [hwald_eq]
    have hvec_meas_mat : Measurable (fun M : Matrix n n ℝ ↦ WithLp.toLp 2 M.vec) :=
      (EuclideanSpace.equiv m ℝ).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun p : m ↦
          (measurable_pi_apply p.1).comp (measurable_pi_apply p.2))
    have hvec_meas : AEMeasurable (fun ω ↦ WithLp.toLp 2 (Δ_hat T ω).vec) (P T) :=
      hvec_meas_mat.comp_aemeasurable (hΔ_meas T)
    exact aemeasurable_const.mul (aemeasurable_quad_form (V_hat T) _ (hV_meas T) hvec_meas)
  have hnull : NullMeasurableSet
      {ω | M ≤ scaleSq T * waldTestStat (V_hat T ω) (Δ_hat T ω)} (P T) :=
    nullMeasurableSet_le aemeasurable_const hmeas
  have hadd := measureReal_add_measureReal_compl₀ hnull
  rw [probReal_univ] at hadd
  linarith

end TestConsistency

/-! ### Section 7.6: High-Dimensional Spectral Test Counterexamples and Repairs (Theorem 7.3) -/

section HighDimSpectralTest

private lemma bddAbove_norm_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : BddAbove (norm '' spectrum ℂ (M.map Complex.ofRealHom)) := by
  refine ⟨(open scoped Matrix.Norms.L2Operator in ‖M.map Complex.ofRealHom‖), ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact norm_le_l2_opNorm_of_mem_spectrum (M.map Complex.ofRealHom) hμ

private lemma norm_le_spectralRadiusReal_of_mem {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map Complex.ofRealHom)) :
    ‖μ‖ ≤ spectralRadiusReal M :=
  le_csSup (bddAbove_norm_spectrum M) ⟨μ, hμ, rfl⟩

/-- The spectral-radius test statistic `specTestStat X` is always bounded above by the Frobenius
norm `‖X‖_F`. -/
theorem specTestStat_le_frobenius_norm {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) : specTestStat X ≤ ‖X‖ := by
  rw [specTestStat_def, spectralRadiusReal_def]
  rcases Set.eq_empty_or_nonempty (spectrum ℂ (X.map Complex.ofRealHom)) with hemp | hne
  · simp [hemp, norm_nonneg]
  · refine csSup_le (hne.image norm) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact (norm_le_l2_opNorm_of_mem_spectrum (X.map Complex.ofRealHom) hμ).trans
      (l2_opNorm_map_ofReal_le_frobenius X)

private lemma spectralRadiusReal_smul_one_unit (c : ℝ) :
    spectralRadiusReal (c • (1 : Matrix Unit Unit ℝ)) = |c| := by
  have hdiag : (c • (1 : Matrix Unit Unit ℝ)).map Complex.ofRealHom =
      (1 : Matrix Unit Unit ℂ) * Matrix.diagonal (fun _ : Unit ↦ (c : ℂ)) *
        (1 : Matrix Unit Unit ℂ)⁻¹ := by ext i j; simp
  have hspec := spectrum_eq_range_of_diagonalizable (c • (1 : Matrix Unit Unit ℝ))
    (1 : Matrix Unit Unit ℂ) (fun _ : Unit ↦ (c : ℂ)) isUnit_one hdiag
  rw [spectralRadiusReal_def, hspec]
  have himg : norm '' Set.range (fun _ : Unit ↦ (c : ℂ)) = {|c|} := by
    ext x; simp [Complex.norm_real, Real.norm_eq_abs]
  rw [himg, csSup_singleton]

/-- **Omitted `Γ₀` factor in the high-dimensional spectral limit**:
On `n = Unit` with `δ = 1`, `D_f = 1`, `Γ₀ = 4 • I_1`, `A = (1/2) • I_1`, and `Γ₁ = 2 • I_1`,
we have `ρ(A) = 1/2 > 0`, `Δ̂ = Δ = A D_f Γ₀ = 2 • I_1`, and `S_n = ρ(Δ̂) → 2 ≠ 1/2 = ρ(A D_f)`. -/
theorem thm_7_3_counterexample_missing_gamma0 :
    let δ : ℝ := 1
    let D_f : Matrix Unit Unit ℝ := 1
    let A : Matrix Unit Unit ℝ := (1 / 2 : ℝ) • 1
    let Γ₀ : Matrix Unit Unit ℝ := (4 : ℝ) • 1
    let Γ₁ : Matrix Unit Unit ℝ := (2 : ℝ) • 1
    let Δ_hat : ℕ → Matrix Unit Unit ℝ := fun _ ↦ (2 : ℝ) • 1
    popMoment δ D_f Γ₀ Γ₁ A = 0 ∧
      0 < spectralRadiusReal A ∧
      (∀ T : ℕ, Δ_hat T = deviationMatrix δ Γ₀ Γ₁) ∧
      Tendsto (fun T : ℕ ↦ specTestStat (Δ_hat T)) atTop (𝓝 2) ∧
      spectralRadiusReal (A * D_f) = 1 / 2 ∧
      ¬ Tendsto (fun T : ℕ ↦ specTestStat (Δ_hat T)) atTop (𝓝 (spectralRadiusReal (A * D_f))) := by
  dsimp only
  have hM : popMoment 1 (1 : Matrix Unit Unit ℝ) ((4 : ℝ) • 1) ((2 : ℝ) • 1)
      ((1 / 2 : ℝ) • 1) = 0 := by
    rw [popMoment_def, effectiveOperator_def]; ext i j; simp; norm_num
  have hρA : spectralRadiusReal ((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)) = 1 / 2 := by
    rw [spectralRadiusReal_smul_one_unit]; norm_num
  have hΔ_eq : ∀ T : ℕ, (2 : ℝ) • (1 : Matrix Unit Unit ℝ) =
      deviationMatrix 1 ((4 : ℝ) • 1) ((2 : ℝ) • 1) := fun _ ↦ by
    rw [deviationMatrix_def]; simp
  have hspec2 : ∀ T : ℕ, specTestStat ((2 : ℝ) • (1 : Matrix Unit Unit ℝ)) = 2 := fun _ ↦ by
    rw [specTestStat_def, spectralRadiusReal_smul_one_unit]; norm_num
  have hAD : ((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)) * 1 = (1 / 2 : ℝ) • 1 := Matrix.mul_one _
  refine ⟨hM, by rw [hρA]; norm_num, hΔ_eq, ?_, by rw [hAD, hρA], ?_⟩
  · rw [funext hspec2]; exact tendsto_const_nhds
  · rw [hAD, hρA]
    intro hlim
    have heq := tendsto_nhds_unique (hlim.congr fun T ↦ hspec2 T) tendsto_const_nhds
    norm_num at heq

/-- **Jordan-block spectral discontinuity under `‖Δ̂ - Δ‖_F → 0`**:
For `m ≥ 2` on `Fin m` with `δ = 1`, `D_f = 1`, `Γ₀ = 1`, `A_m = J_m + E_m`
(`(E_m)_{m-1, 0} = 2⁻ᵐ`), and `Δ̂_m = J_m`, we have `ρ(A_m) ≥ 1/2 > 0` and
`‖Δ̂_m - A_m D_f Γ₀‖_F = 2⁻ᵐ → 0`, yet `S_{n_m}(Δ̂_m) = ρ(J_m) = 0` for all `m ≥ 2`, so
`S_{n_m} ↛ ρ(A_m D_f)`. -/
theorem thm_7_3_counterexample_jordan_discontinuity :
    let E : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ :=
      fun m ↦ Matrix.of fun i j : Fin m ↦
        if i.val + 1 = m ∧ j.val = 0 then (1 / 2 : ℝ) ^ m else 0
    let A : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ := fun m ↦ jordanNilpotent m + E m
    let D_f : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ := fun _ ↦ 1
    let Γ₀ : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ := fun _ ↦ 1
    let Δ_hat : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ := fun m ↦ jordanNilpotent m
    (∀ m ≥ 2, 1 / 2 ≤ spectralRadiusReal (A m) ∧ 0 < spectralRadiusReal (A m)) ∧
      (∀ m ≥ 2, ‖Δ_hat m - A m * D_f m * Γ₀ m‖ = (1 / 2 : ℝ) ^ m) ∧
      Tendsto (fun m ↦ ‖Δ_hat m - A m * D_f m * Γ₀ m‖) atTop (𝓝 0) ∧
      (∀ m ≥ 2, specTestStat (Δ_hat m) = 0) ∧
      ¬ Tendsto (fun m ↦ |specTestStat (Δ_hat m) - spectralRadiusReal (A m * D_f m)|)
        atTop (𝓝 0) := by
  dsimp only
  let E : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ :=
    fun m ↦ Matrix.of fun i j : Fin m ↦
      if i.val + 1 = m ∧ j.val = 0 then (1 / 2 : ℝ) ^ m else 0
  let A : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ := fun m ↦ jordanNilpotent m + E m
  obtain ⟨_, hJ_spec, hE_norm, hE_tendsto, hA_eig⟩ := thm_6_2_counterexample_jordan
  have hρA : ∀ m ≥ 2, 1 / 2 ≤ spectralRadiusReal (A m) ∧ 0 < spectralRadiusReal (A m) := by
    intro m hm
    have hle : ‖(1 / 2 : ℂ)‖ ≤ spectralRadiusReal (A m) :=
      norm_le_spectralRadiusReal_of_mem (hA_eig m hm)
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [Complex.norm_div, norm_one, Complex.norm_ofNat]
    rw [hnorm] at hle
    exact ⟨hle, lt_of_lt_of_le (by norm_num) hle⟩
  have hdiff : ∀ m ≥ 2, ‖jordanNilpotent m - A m * 1 * 1‖ = (1 / 2 : ℝ) ^ m := by
    intro m hm
    rw [Matrix.mul_one, Matrix.mul_one, norm_sub_rev]
    exact hE_norm m hm
  have hdiff_tendsto : Tendsto (fun m ↦ ‖jordanNilpotent m - A m * 1 * 1‖) atTop (𝓝 0) :=
    hE_tendsto.congr fun m ↦ by rw [Matrix.mul_one, Matrix.mul_one, norm_sub_rev]
  have hspecJ : ∀ m ≥ 2, specTestStat (jordanNilpotent m) = 0 := by
    intro m hm
    rw [specTestStat_def, spectralRadiusReal_def]
    have h0_mem : (0 : ℂ) ∈ spectrum ℂ ((jordanNilpotent m).map Complex.ofRealHom) := by
      rw [spectrum.mem_iff]
      intro hu
      let M₀ : Matrix (Fin m) (Fin m) ℂ :=
        algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) 0 - (jordanNilpotent m).map Complex.ofRealHom
      have hdet : IsUnit M₀.det := (Matrix.isUnit_iff_isUnit_det M₀).mp hu
      let j₀ : Fin m := ⟨0, by omega⟩
      have hcol0 : ∀ i : Fin m, M₀ i j₀ = 0 := fun i ↦ by simp [M₀, j₀, jordanNilpotent_apply]
      rw [Matrix.det_eq_zero_of_column_eq_zero j₀ hcol0] at hdet
      exact not_isUnit_zero hdet
    have hset : spectrum ℂ ((jordanNilpotent m).map Complex.ofRealHom) = {0} := by
      ext μ
      exact ⟨fun hμ ↦ hJ_spec m μ hμ, fun hμ ↦ by rw [Set.mem_singleton_iff.mp hμ]; exact h0_mem⟩
    have himg : norm '' spectrum ℂ ((jordanNilpotent m).map Complex.ofRealHom) = {0} := by
      rw [hset]; ext x; simp
    rw [himg, csSup_singleton]
  refine ⟨hρA, hdiff, hdiff_tendsto, hspecJ, ?_⟩
  intro hlim
  obtain ⟨m, hm_lt, hm2⟩ :=
    ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_ge_atTop 2)).exists
  have hge := (hρA m hm2).1
  rw [hspecJ m hm2, Matrix.mul_one, zero_sub, abs_neg,
    abs_of_nonneg (lt_of_lt_of_le (by norm_num) hge).le] at hm_lt
  linarith

/-- **Weyl Lipschitz continuity of `spectralRadiusReal` on symmetric matrices**:
For any two real symmetric matrices `A, B : Matrix n n ℝ`,
`|spectralRadiusReal A - spectralRadiusReal B| ≤ ‖A - B‖_F`. -/
theorem abs_spectralRadiusReal_sub_le_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    |spectralRadiusReal A - spectralRadiusReal B| ≤ ‖A - B‖ := by
  have hspec_symm : ∀ {M : Matrix n n ℝ} (hM : M.IsSymm),
      spectralRadiusReal M =
        sSup (Set.range fun i : Fin (Fintype.card n) ↦
          |(Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ i|) := by
    intro M hM
    let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
    let U : Matrix n n ℝ := hH.eigenvectorUnitary.1
    let Uc : Matrix n n ℂ := U.map Complex.ofRealHom
    have hUU : U * Uᵀ = 1 := by
      have h := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
    have hUc_mul : Uc * Uᵀ.map Complex.ofRealHom = 1 := by
      ext i j
      simpa [Uc, Matrix.mul_apply, Matrix.one_apply] using
        congrArg Complex.ofRealHom (congrFun (congrFun hUU i) j)
    have hUc_mul' : Uᵀ.map Complex.ofRealHom * Uc = 1 := by
      ext i j
      simpa [Uc, Matrix.mul_apply, Matrix.one_apply] using
        congrArg Complex.ofRealHom (congrFun (congrFun hUtU i) j)
    have hUc_unit : IsUnit Uc := ⟨⟨Uc, Uᵀ.map Complex.ofRealHom, hUc_mul, hUc_mul'⟩, rfl⟩
    have hUc_inv : Uc⁻¹ = Uᵀ.map Complex.ofRealHom := by
      rw [← Matrix.mul_one Uc⁻¹, ← hUc_mul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Uc).mp hUc_unit), Matrix.one_mul]
    have hspec : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      have h := hH.spectral_theorem
      rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hdiag : M.map Complex.ofRealHom =
        Uc * Matrix.diagonal (fun k : n ↦ (hH.eigenvalues k : ℂ)) * Uc⁻¹ := by
      rw [hUc_inv]
      ext i j
      simpa [Uc, Matrix.mul_apply, Matrix.diagonal_apply] using
        congrArg Complex.ofRealHom (congrFun (congrFun hspec i) j)
    rw [spectralRadiusReal_def,
      spectrum_eq_range_of_diagonalizable M Uc (fun k : n ↦ (hH.eigenvalues k : ℂ)) hUc_unit hdiag]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Complex.norm_real,
      Real.norm_eq_abs]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e i, ?_⟩⟩
    dsimp only [Matrix.IsHermitian.eigenvalues, e]
    rwa [Equiv.symm_apply_apply]
  rcases isEmpty_or_nonempty n with hn | _
  · have h_empty : ∀ M : Matrix n n ℝ, spectralRadiusReal M = 0 := by
      intro M
      rw [spectralRadiusReal_def]
      have hemp : spectrum ℂ (M.map Complex.ofRealHom) = ∅ := by
        ext μ
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hμ
        rw [spectrum.mem_iff] at hμ
        exact hμ ⟨⟨algebraMap ℂ (Matrix n n ℂ) μ - M.map Complex.ofRealHom, 0,
          by ext i; exact (hn.false i).elim, by ext i; exact (hn.false i).elim⟩, rfl⟩
      rw [hemp]
      simp
    rw [h_empty A, h_empty B, sub_zero, abs_zero]
    exact norm_nonneg _
  · have hfin_ne : Nonempty (Fin (Fintype.card n)) := ⟨⟨0, Fintype.card_pos⟩⟩
    have hle_one : ∀ {X Y : Matrix n n ℝ} (hX : X.IsSymm) (hY : Y.IsSymm),
        spectralRadiusReal X ≤ spectralRadiusReal Y + ‖X - Y‖ := by
      intro X Y hX hY
      rw [hspec_symm hX]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      let hHX := Matrix.isHermitian_iff_isSymm.mpr hX
      let hHY := Matrix.isHermitian_iff_isSymm.mpr hY
      have hweyl := thm_6_2_symmetric_weyl_consistency hY hX i
      have hY_le : |hHY.eigenvalues₀ i| ≤ spectralRadiusReal Y := by
        rw [hspec_symm hY]
        exact le_csSup (Set.toFinite _).bddAbove ⟨i, rfl⟩
      have htri : |hHX.eigenvalues₀ i| ≤
          |hHY.eigenvalues₀ i| + |hHX.eigenvalues₀ i - hHY.eigenvalues₀ i| := by
        simpa only [add_sub_cancel] using
          abs_add_le (hHY.eigenvalues₀ i) (hHX.eigenvalues₀ i - hHY.eigenvalues₀ i)
      linarith
    rw [abs_sub_le_iff]
    refine ⟨by linarith [hle_one hA hB], ?_⟩
    have hrev : ‖B - A‖ = ‖A - B‖ := norm_sub_rev B A
    linarith [hle_one hB hA]

/-- **High-dimensional spectral test consistency under symmetry**:
For any growing-dimension sequence `n k` (`k : ι`), if `Δ k` and `Δ̂ k ω` are symmetric and
`‖Δ̂ k ω - Δ k‖_F → 0` in probability, then `|S_{n_k}(Δ̂ k ω) - ρ(Δ k)| → 0` in probability
regardless of how fast `Fintype.card (n k)` grows. -/
theorem thm_7_3_symmetric_weyl_consistency {ι : Type*} {l : Filter ι}
    {n : ι → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)]
    (Δ : (k : ι) → Matrix (n k) (n k) ℝ)
    (Δ_hat : (k : ι) → Ω k → Matrix (n k) (n k) ℝ)
    (hΔ_symm : ∀ k, (Δ k).IsSymm)
    (hΔhat_symm : ∀ k ω, (Δ_hat k ω).IsSymm)
    (hΔ_conv : ∀ η > 0, Tendsto (fun k ↦ (P k).real {ω | η ≤ ‖Δ_hat k ω - Δ k‖}) l (𝓝 0)) :
    ∀ η > 0, Tendsto (fun k ↦
      (P k).real {ω | η ≤ |specTestStat (Δ_hat k ω) - spectralRadiusReal (Δ k)|}) l (𝓝 0) := by
  intro η hη
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono ?_)
    (hΔ_conv η hη)
  intro ω hω
  simp only [Set.mem_ofPred_eq, specTestStat_def] at hω ⊢
  exact hω.trans (abs_spectralRadiusReal_sub_le_of_isSymm (hΔhat_symm k ω) (hΔ_symm k))

/-- **Symmetric spectral test consistency at `Γ₀ = I` (`S_n → ρ(A D_f)`)**:
When `Γ₀ k = 1`, `Γ₁ k = [(1 - δ k) I + A k * D_f k]`, `A k * D_f k` and `Δ̂ k ω` are symmetric,
and `‖Δ̂ k ω - Δ k‖_F → 0` in probability, `|S_{n_k}(Δ̂ k ω) - ρ(A k * D_f k)| → 0` in
probability. -/
theorem thm_7_3_symmetric_weyl_consistency_at_identity {ι : Type*} {l : Filter ι}
    {n : ι → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)]
    (δ : ι → ℝ) (D_f Γ₁ A : (k : ι) → Matrix (n k) (n k) ℝ)
    (hM : ∀ k, popMoment (δ k) (D_f k) 1 (Γ₁ k) (A k) = 0)
    (hAD_symm : ∀ k, (A k * D_f k).IsSymm)
    (Δ_hat : (k : ι) → Ω k → Matrix (n k) (n k) ℝ)
    (hΔhat_symm : ∀ k ω, (Δ_hat k ω).IsSymm)
    (hΔ_conv : ∀ η > 0, Tendsto (fun k ↦
      (P k).real {ω | η ≤ ‖Δ_hat k ω - deviationMatrix (δ k) 1 (Γ₁ k)‖}) l (𝓝 0)) :
    ∀ η > 0, Tendsto (fun k ↦
      (P k).real {ω | η ≤ |specTestStat (Δ_hat k ω) - spectralRadiusReal (A k * D_f k)|})
      l (𝓝 0) := by
  have hΔ_eq : ∀ k, deviationMatrix (δ k) 1 (Γ₁ k) = A k * D_f k := by
    intro k
    rw [deviationMatrix_eq_mul_of_popMoment_zero (δ k) (D_f k) 1 (Γ₁ k) (A k) (hM k),
      Matrix.mul_one]
  have hΔ_symm : ∀ k, (deviationMatrix (δ k) 1 (Γ₁ k)).IsSymm := fun k ↦ by
    rw [hΔ_eq k]
    exact hAD_symm k
  intro η hη
  simpa only [hΔ_eq] using
    thm_7_3_symmetric_weyl_consistency (fun k ↦ deviationMatrix (δ k) 1 (Γ₁ k))
      Δ_hat hΔ_symm hΔhat_symm hΔ_conv η hη

/-- **Bauer--Fike spectral-radius perturbation upper bound**:
If `Δ₀` is diagonalizable over `ℂ` as `Δ₀ = V diag(λ) V⁻¹` (`IsUnit V`), then for any matrix
`Δ̂`, `specTestStat Δ̂ ≤ spectralRadiusReal Δ₀ + ‖V‖_op ‖V⁻¹‖_op ‖Δ̂ - Δ₀‖_F`. -/
theorem thm_7_3_bauer_fike_upper_bound {n : Type*} [Fintype n] [DecidableEq n]
    (Δ₀ Δ_hat : Matrix n n ℝ) (V : Matrix n n ℂ) (lam : n → ℂ)
    (hV : IsUnit V) (hdiag : Δ₀.map Complex.ofRealHom = V * Matrix.diagonal lam * V⁻¹) :
    specTestStat Δ_hat ≤
      spectralRadiusReal Δ₀ +
        (open scoped Matrix.Norms.L2Operator in ‖V‖ * ‖V⁻¹‖) * ‖Δ_hat - Δ₀‖ := by
  have hhop_nn : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖V‖ * ‖V⁻¹‖) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [specTestStat_def, spectralRadiusReal_def]
  rcases Set.eq_empty_or_nonempty (spectrum ℂ (Δ_hat.map Complex.ofRealHom)) with hemp | hne
  · simp only [hemp, Set.image_empty, Real.sSup_empty]
    have hρ_nn : 0 ≤ spectralRadiusReal Δ₀ := by
      rw [spectralRadiusReal_def]
      rcases Set.eq_empty_or_nonempty (spectrum ℂ (Δ₀.map Complex.ofRealHom)) with h0 | h1
      · simp [h0]
      · exact le_csSup_of_le (bddAbove_norm_spectrum Δ₀) (Set.mem_image_of_mem norm h1.some_mem)
          (norm_nonneg _)
    exact add_nonneg hρ_nn (mul_nonneg hhop_nn (norm_nonneg _))
  · refine csSup_le (hne.image norm) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨k, hk⟩ := thm_6_2_bauer_fike_bound Δ₀ Δ_hat V lam hV hdiag hμ
    have hlam_mem : lam k ∈ spectrum ℂ (Δ₀.map Complex.ofRealHom) := by
      rw [spectrum_eq_range_of_diagonalizable Δ₀ V lam hV hdiag]
      exact ⟨k, rfl⟩
    have hlam_le : ‖lam k‖ ≤ spectralRadiusReal Δ₀ :=
      norm_le_spectralRadiusReal_of_mem hlam_mem
    have hop_le : (open scoped Matrix.Norms.L2Operator in ‖Δ_hat - Δ₀‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖Δ_hat - Δ₀‖) :=
      l2_opNorm_le_frobenius_real (Δ_hat - Δ₀)
    have htri : ‖μ‖ ≤ ‖lam k‖ + ‖μ - lam k‖ := by
      simpa only [add_sub_cancel] using norm_add_le (lam k) (μ - lam k)
    exact (htri.trans (add_le_add hlam_le hk)).trans (by gcongr)

/-- **High-dimensional spectral test consistency under diagonalizability**:
When `Δ₀ k` and `Δ̂ k ω` are diagonalizable over `ℂ` with eigenvector condition-number envelope
`κ k` satisfying `κ k * ‖Δ̂ k ω - Δ₀ k‖_F → 0` in probability, `|S_{n_k}(Δ̂ k ω) - ρ(Δ₀ k)| → 0`
in probability. -/
theorem thm_7_3_diagonalizable_consistency {ι : Type*} {l : Filter ι}
    {n : ι → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ι) → Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)]
    (Δ₀ : (k : ι) → Matrix (n k) (n k) ℝ)
    (Δ_hat : (k : ι) → Ω k → Matrix (n k) (n k) ℝ)
    (V : (k : ι) → Matrix (n k) (n k) ℂ) (lam : (k : ι) → n k → ℂ)
    (V_hat : (k : ι) → Ω k → Matrix (n k) (n k) ℂ) (lam_hat : (k : ι) → Ω k → n k → ℂ)
    (κ : ι → ℝ)
    (hV : ∀ k, IsUnit (V k))
    (hdiag : ∀ k, (Δ₀ k).map Complex.ofRealHom = V k * Matrix.diagonal (lam k) * (V k)⁻¹)
    (hVhat : ∀ k ω, IsUnit (V_hat k ω))
    (hdiag_hat : ∀ k ω,
      (Δ_hat k ω).map Complex.ofRealHom = V_hat k ω * Matrix.diagonal (lam_hat k ω) * (V_hat k ω)⁻¹)
    (hκ_V : ∀ k, (open scoped Matrix.Norms.L2Operator in ‖V k‖ * ‖(V k)⁻¹‖) ≤ κ k)
    (hκ_Vhat : ∀ k ω,
      (open scoped Matrix.Norms.L2Operator in ‖V_hat k ω‖ * ‖(V_hat k ω)⁻¹‖) ≤ κ k)
    (hconv : ∀ η > 0, Tendsto (fun k ↦ (P k).real {ω | η ≤ κ k * ‖Δ_hat k ω - Δ₀ k‖}) l (𝓝 0)) :
    ∀ η > 0, Tendsto (fun k ↦
      (P k).real {ω | η ≤ |specTestStat (Δ_hat k ω) - spectralRadiusReal (Δ₀ k)|}) l (𝓝 0) := by
  intro η hη
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono ?_)
    (hconv η hη)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 := thm_7_3_bauer_fike_upper_bound (Δ₀ k) (Δ_hat k ω) (V k) (lam k) (hV k) (hdiag k)
  have h2 := thm_7_3_bauer_fike_upper_bound (Δ_hat k ω) (Δ₀ k)
    (V_hat k ω) (lam_hat k ω) (hVhat k ω) (hdiag_hat k ω)
  rw [specTestStat_def] at h1 h2
  rw [norm_sub_rev] at h2
  have h1' : spectralRadiusReal (Δ_hat k ω) ≤
      spectralRadiusReal (Δ₀ k) + κ k * ‖Δ_hat k ω - Δ₀ k‖ :=
    h1.trans (by gcongr; exact hκ_V k)
  have h2' : spectralRadiusReal (Δ₀ k) ≤
      spectralRadiusReal (Δ_hat k ω) + κ k * ‖Δ_hat k ω - Δ₀ k‖ :=
    h2.trans (by gcongr; exact hκ_Vhat k ω)
  have habs : |spectralRadiusReal (Δ_hat k ω) - spectralRadiusReal (Δ₀ k)| ≤
      κ k * ‖Δ_hat k ω - Δ₀ k‖ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact hω.trans habs

end HighDimSpectralTest
end Papers.arxiv_2604_04961
end
