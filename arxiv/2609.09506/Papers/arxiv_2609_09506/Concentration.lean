module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09506.LeastSquares
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import PaperLib.Analysis.Matrix.HermitianInverse

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Empirical Gramian Concentration and Finite-Sample Weight Approximation

This module formalizes Section 4 (`sec:posls`, subsections `subsec:gramian-concentration` through
`subsec:finite-sample-weight-approximation`) and the proof of `lemma:G-chernoff` in Appendix B
(`app:G-chernoff`), together with `thm:finite-sample-weight-approximation`, of Filip Bělík, Akil
Narayan, and John Turnage, *"Constructive Tchakaloff results and well-conditioned quadrature through
randomized least squares"* (`arXiv:2609.09506`).

## Main declarations

- `c₀_const`, `c₀_const_def`, `c₀_const_pos`, `c₀_const_lt_one`, `measurable_empGramian`,
  `measurableSet_gramian_ball`, `measurableSet_inv_gramian_good`.
- `gramian_concentration` (`lemma:G-chernoff`).
- `inv_gramian_concentration`, `probReal_inv_gramian_good_ge` (`lemma:F-chernoff`).
- `deterministic_weight_perturbation`, `deterministic_weight_perturbation_rel_div`,
  `deterministic_good_node_bounds` (`lemma:deterministic-weight-perturbation`,
  `cor:deterministic-good-node-bounds`).
- `admissible_M_window` (`lemma:admissible-M-window`).
- `ApproxVariant`, `approxAmpFactor`, `approxGoodSet`, `approxTailProb`, `IsVariantAdmissible`,
  `finite_sample_weight_approx`, `finite_sample_weight_approx_rel`,
  `finite_sample_weight_approx_abs` (`thm:finite-sample-weight-approximation`).

## Source correspondence

- `ls-positive-weights.tex`
  (`\label{sec:posls}`, `\label{lemma:G-chernoff}`–
   `\label{subsec:finite-sample-weight-approximation}`).
- `lemmas.tex`.
- `preliminaries.tex`.

## Formalization Notes

None for the declarations in this file.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09506

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology BigOperators ComplexOrder MatrixOrder
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Constants, Measurability, and Gramian Concentration (`lemma:G-chernoff`) -/

section ConstantsAndMeasurability

/-- Inverse-Gramian perturbation threshold constant `c₀ = 1 - 2^{-1/2}` (`lemma:F-chernoff`). -/
def c₀_const : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))

lemma c₀_const_def : c₀_const = 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by rfl

private lemma c₀_const_eq_one_sub_inv_sqrt : c₀_const = 1 - (Real.sqrt 2)⁻¹ := by
  rw [c₀_const_def, Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]

lemma c₀_const_pos : 0 < c₀_const := by
  rw [c₀_const_eq_one_sub_inv_sqrt, sub_pos]
  exact inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))

lemma c₀_const_lt_one : c₀_const < 1 := by
  rw [c₀_const_eq_one_sub_inv_sqrt]
  linarith [inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]

private lemma inv_one_sub_div_sqrt_two_le {δ : ℝ} (hδ : δ ≤ c₀_const) :
    0 < 1 - δ / Real.sqrt 2 ∧ (1 - δ / Real.sqrt 2)⁻¹ ≤ Real.sqrt 2 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : (Real.sqrt 2)⁻¹ ≤ 1 - δ / Real.sqrt 2 := by
    have hdiv := div_le_div_of_nonneg_right
      (c₀_const_eq_one_sub_inv_sqrt ▸ hδ) hs2_pos.le
    have hid : (1 - (Real.sqrt 2)⁻¹) / Real.sqrt 2 = (Real.sqrt 2)⁻¹ - 1 / 2 := by
      field_simp [hs2_pos.ne']; linarith [hs2_sq]
    have h2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      field_simp [hs2_pos.ne']; exact hs2_sq.symm
    linarith
  have hpos : 0 < 1 - δ / Real.sqrt 2 := lt_of_lt_of_le (inv_pos.mpr hs2_pos) h1
  refine ⟨hpos, (inv_le_iff_one_le_mul₀ hpos).mpr ?_⟩
  calc (1 : ℝ) = Real.sqrt 2 * (Real.sqrt 2)⁻¹ := (mul_inv_cancel₀ hs2_pos.ne').symm
    _ ≤ Real.sqrt 2 * (1 - δ / Real.sqrt 2) := mul_le_mul_of_nonneg_left h1 hs2_pos.le

private lemma isHermitian_smul_real {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma star_dotProduct_vecMulVec_star {N : ℕ} (v x : Fin N → ℂ) :
    star x ⬝ᵥ Matrix.vecMulVec (star v) v *ᵥ x = star (v ⬝ᵥ x) * (v ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_vecMulVec_star {N : ℕ} (v : Fin N → ℂ) :
    (Matrix.vecMulVec (star v) v).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext; simp [Matrix.vecMulVec_apply, mul_comm])
    fun x ↦ ?_
  rw [star_dotProduct_vecMulVec_star, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.nonneg_iff]
  exact ⟨by rw [RCLike.ofReal_re]; exact sq_nonneg _, by rw [RCLike.ofReal_im]⟩

private lemma empGramian_summand_le {D : Type*} {N M : ℕ} (hM : 0 < M) {φ : Fin N → D → ℂ}
    {τsq : D → ℝ} {Q : ℝ} (y : D) (hy_pos : 0 < τsq y) (hy_Q : christoffel φ y / τsq y ≤ Q) :
    (((M : ℝ) * τsq y)⁻¹ : ℝ) • Matrix.vecMulVec (star fun j ↦ φ j y) (fun k ↦ φ k y) ≤
      (Q / (M : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  set c : ℝ := ((M : ℝ) * τsq y)⁻¹
  set v : Fin N → ℂ := fun j ↦ φ j y
  set R : ℝ := Q / (M : ℝ)
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg M) hy_pos.le)
  rw [Matrix.le_iff]
  have hH : (R • (1 : Matrix (Fin N) (Fin N) ℂ) - c • Matrix.vecMulVec (star v) v).IsHermitian :=
    (isHermitian_smul_real isHermitian_one R).sub
      (isHermitian_smul_real (posSemidef_vecMulVec_star v).isHermitian c)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
  have hq1 :
      RCLike.re (star x ⬝ᵥ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ x) = ∑ j : Fin N, ‖x j‖ ^ 2 := by
    simp only [one_mulVec, dotProduct, Pi.star_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hq2 : RCLike.re (star x ⬝ᵥ Matrix.vecMulVec (star v) v *ᵥ x) = ‖v ⬝ᵥ x‖ ^ 2 := by
    rw [star_dotProduct_vecMulVec_star, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  have hcs : ‖v ⬝ᵥ x‖ ^ 2 ≤ christoffel φ y * ∑ j : Fin N, ‖x j‖ ^ 2 := by
    rw [christoffel_def]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le Finset.univ fun j ↦ v j * x j).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖v j‖) (fun j ↦ ‖x j‖))
  have hcR : c * christoffel φ y ≤ R := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [show c * christoffel φ y = (christoffel φ y / τsq y) / (M : ℝ) by
      simp only [c]; field_simp [hM_pos.ne', hy_pos.ne']]
    exact div_le_div_of_nonneg_right hy_Q hM_pos.le
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re,
    hq1, hq2, sub_nonneg]
  calc c * ‖v ⬝ᵥ x‖ ^ 2 ≤ c * (christoffel φ y * ∑ j : Fin N, ‖x j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hc_nn
    _ ≤ R * ∑ j : Fin N, ‖x j‖ ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcR (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma measurable_matrix_of {D : Type*} [MeasurableSpace D] {N : ℕ}
    {f : D → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ j k, Measurable fun y ↦ f y j k) :
    Measurable f :=
  (continuous_matrix fun j k ↦ (continuous_apply k).comp (continuous_apply j)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ hf j k)

lemma measurable_empGramian {D : Type*} [MeasurableSpace D] {μ : Measure D} {N M : ℕ}
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) {τsq : D → ℝ} (hτ : Measurable τsq) :
    Measurable (empGramian φ τsq : (Fin M → D) → Matrix (Fin N) (Fin N) ℂ) := by
  refine measurable_matrix_of fun j k ↦ ?_
  simp_rw [empGramian_apply]
  refine Finset.measurable_sum _ fun m _ ↦ ?_
  exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (hτ.comp (measurable_pi_apply m))).inv)).mul
    ((continuous_star.measurable.comp ((hφ.measurable j).comp (measurable_pi_apply m))).mul
      ((hφ.measurable k).comp (measurable_pi_apply m)))

lemma measurableSet_gramian_ball {D : Type*} [MeasurableSpace D] {μ : Measure D} {N M : ℕ}
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) {τsq : D → ℝ} (hτ : Measurable τsq)
    (δ : ℝ) : MeasurableSet { ω : Fin M → D | δ < ‖empGramian φ τsq ω - 1‖ } :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet.preimage
    (measurable_empGramian hφ hτ)

lemma measurableSet_inv_gramian_good {D : Type*} [MeasurableSpace D] {μ : Measure D} {N M : ℕ}
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) {τsq : D → ℝ} (hτ : Measurable τsq)
    (δ : ℝ) :
    MeasurableSet { ω : Fin M → D |
      IsUnit (empGramian φ τsq ω) ∧ ‖(empGramian φ τsq ω)⁻¹ - 1‖ ≤ δ } := by
  let U : Set (Matrix (Fin N) (Fin N) ℂ) := { A | IsUnit A }
  let V : Set (Matrix (Fin N) (Fin N) ℂ) := { A | IsUnit A ∧ δ < ‖A⁻¹ - 1‖ }
  have hU_open : IsOpen U := by
    rw [show U = { A : Matrix (Fin N) (Fin N) ℂ | A.det ≠ 0 } by
      ext A; simp [U, Matrix.isUnit_iff_isUnit_det]]
    exact isOpen_ne.preimage continuous_id.matrix_det
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro A hA
    have hcont : ContinuousAt (fun B : Matrix (Fin N) (Fin N) ℂ ↦ ‖B⁻¹ - 1‖) A :=
      ((continuousAt_id.matrix_inv (by simpa [Matrix.isUnit_iff_isUnit_det] using hA.1)).sub
        continuousAt_const).norm
    exact Filter.inter_mem (hU_open.mem_nhds hA.1)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hA.2))
  have hset : { A : Matrix (Fin N) (Fin N) ℂ | IsUnit A ∧ ‖A⁻¹ - 1‖ ≤ δ } = U \ V := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, U, V, not_and, not_lt]
    exact ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2⟩, fun h ↦ ⟨h.1, h.2 h.1⟩⟩
  exact ((hset ▸ hU_open.measurableSet.diff hV_open.measurableSet)).preimage
    (measurable_empGramian hφ hτ)

end ConstantsAndMeasurability

section GramianConcentration

variable {D : Type*} [MeasurableSpace D]

private lemma samplingParamQ_ge_dim_toReal {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤) :
    (N : ℝ) ≤ (samplingParamQ μ φ τsq).toReal := by
  have hle := samplingParamQ_ge_dim hφ hτ
  rw [← ENNReal.ofReal_natCast] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hQ).mp hle

private lemma l2_opNorm_le_of_posSemidef_le_smul_one {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} {R : ℝ} (hR : 0 ≤ R) (h0 : 0 ≤ A)
    (hAR : A ≤ R • (1 : Matrix (Fin N) (Fin N) ℂ)) : ‖A‖ ≤ R := by
  have hH := (Matrix.nonneg_iff_posSemidef.mp h0).isHermitian
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ ?_
  have hnn := (Matrix.nonneg_iff_posSemidef.mp h0).eigenvalues_nonneg i
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hH.eigenvectorBasis i)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hH.eigenvectorBasis.norm_eq_one i,
    dotProduct_comm] at hi
  have h1 : RCLike.re (star (hH.eigenvectorBasis i).ofLp ⬝ᵥ
      (hH.eigenvectorBasis i).ofLp) = 1 := by
    simpa only [one_pow, RCLike.ofReal_one, RCLike.one_re] using congrArg RCLike.re hi
  have hle : hH.eigenvalues i ≤ R := by
    simpa only [sub_mulVec, smul_mulVec, one_mulVec, hH.mulVec_eigenvectorBasis i,
      dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re, h1, mul_one,
      sub_nonneg] using (Matrix.le_iff.mp hAR).re_dotProduct_nonneg (hH.eigenvectorBasis i).ofLp
  simpa [Real.norm_of_nonneg hnn] using hle

/-- Empirical Gramian concentration (`lemma:G-chernoff`, `ls-positive-weights.tex:22-38`,
`lemmas.tex:326-399`). -/
theorem gramian_concentration {μ : Measure D} {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (hM_log : (3 * (samplingParamQ μ φ τsq).toReal / δ ^ 2) *
      Real.log (2 * (N : ℝ) / ε) ≤ (M : ℝ)) :
    (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
      { ω : Fin M → D | δ < ‖empGramian φ τsq ω - 1‖ } ≤ ε := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let ρ : Measure D := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  let ρM : Measure (Fin M → D) := Measure.pi fun _ : Fin M ↦ ρ
  let Q : ℝ := (samplingParamQ μ φ τsq).toReal
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hQ_pos : 0 < Q := lt_of_lt_of_le hN_pos (samplingParamQ_ge_dim_toReal hφ hτ hQ)
  let R : ℝ := Q / (M : ℝ)
  have hR : 0 < R := div_pos hQ_pos hM_pos
  let g : D → Matrix (Fin N) (Fin N) ℂ := fun y ↦
    (((M : ℝ) * τsq y)⁻¹ : ℝ) • Matrix.vecMulVec (star fun j ↦ φ j y) (fun k ↦ φ k y)
  have hg_meas : Measurable g := by
    refine measurable_matrix_of fun j k ↦ ?_
    simp_rw [g, Matrix.smul_apply, Matrix.vecMulVec_apply]
    exact ((measurable_const.mul hτ.measurable).inv).smul
      ((continuous_star.measurable.comp (hφ.measurable j)).mul (hφ.measurable k))
  let X : Fin M → (Fin M → D) → Matrix (Fin N) (Fin N) ℂ := fun m ω ↦ g (ω m)
  have hX_sum : ∀ ω : Fin M → D, ∑ m : Fin M, X m ω = empGramian φ τsq ω := fun ω ↦ by
    rw [empGramian_eq_sum_rankOne]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ext j k; simp [X, g, Matrix.smul_apply, Complex.real_smul, Matrix.vecMulVec_apply]
  have hX_ind : iIndepFun X ρM :=
    (iIndepFun_pi (X := fun _ : Fin M ↦ (id : D → D)) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hX_meas : ∀ m : Fin M, AEMeasurable (X m) ρM := fun m ↦
    (hg_meas.comp (measurable_pi_apply m)).aemeasurable
  have hX_nonneg : ∀ m ∈ (Finset.univ : Finset (Fin M)), ∀ ω, 0 ≤ X m ω := fun m _ ω ↦
    Matrix.nonneg_iff_posSemidef.mpr ((posSemidef_vecMulVec_star _).smul
      (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg M) (hτ.nonneg (ω m)))))
  have hX_le : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      ∀ᵐ ω ∂ρM, X m ω ≤ R • (1 : Matrix (Fin N) (Fin N) ℂ) := fun m _ ↦ by
    filter_upwards [(measurePreserving_eval (fun _ : Fin M ↦ ρ) m).quasiMeasurePreserving.ae
      ((ae_samplingMeasure_density_pos hτ).and (ae_christoffel_div_density_le_Q hτ hQ))] with
      ω ⟨hy_pos, hy_Q⟩
    exact empGramian_summand_le hM (ω m) hy_pos hy_Q
  have hmean : ∑ m : Fin M, ∫ ω, X m ω ∂ρM = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have hX_int : ∀ m : Fin M, Integrable (X m) ρM := fun m ↦
      Integrable.of_bound (hX_meas m).aestronglyMeasurable R
        ((hX_le m (Finset.mem_univ m)).mono fun ω hω ↦
          l2_opNorm_le_of_posSemidef_le_smul_one hR.le (hX_nonneg m (Finset.mem_univ m) ω) hω)
    rw [← integral_finsetSum _ fun m _ ↦ hX_int m]
    have hG_int : Integrable (empGramian φ τsq) ρM :=
      (integrable_finsetSum _ fun m _ ↦ hX_int m).congr (ae_of_all _ hX_sum)
    simp_rw [hX_sum]; ext j k
    let E : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
      { toFun := fun A ↦ A j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_id.matrix_elem j k }
    have hcomm := (E.integral_comp_comm hG_int).symm
    change (∫ ω, empGramian φ τsq ω ∂ρM) j k = ∫ ω, empGramian φ τsq ω j k ∂ρM at hcomm
    rw [hcomm, integral_empGramian_pi hM hφ hτ j k, Matrix.one_apply]
  have hup := Matrix.probReal_maxEigenvalue_sum_ge_le_exp_div_three hX_ind hX_meas hR
    (s := Finset.univ) (μ_max := 1) (δ := δ) hX_nonneg (fun m _ ↦ hX_le m (Finset.mem_univ m))
    (by rw [hmean, one_smul]) hδ0.le hδ1.le
  have hlo := Matrix.probReal_minEigenvalue_sum_le_exp_div_three hX_ind hX_meas hR zero_le_one
    (s := Finset.univ) (μ_min := 1) (δ := δ) hX_nonneg (fun m _ ↦ hX_le m (Finset.mem_univ m))
    (by rw [hmean, one_smul]) hδ0.le hδ1
  have hsub_ev : { ω : Fin M → D | δ < ‖empGramian φ τsq ω - 1‖ } ⊆
      { ω | (1 + δ) * 1 ≤ (isHermitian_sum_of_nonneg hX_nonneg ω).maxEigenvalue } ∪
      { ω | (isHermitian_sum_of_nonneg hX_nonneg ω).minEigenvalue ≤ (1 - δ) * 1 } := by
    intro ω hω; by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [Set.mem_ofPred_eq, mul_one, not_le] at hnot
    set hH := isHermitian_sum_of_nonneg hX_nonneg ω
    have hI : (1 : Matrix (Fin N) (Fin N) ℂ).IsHermitian := isHermitian_one
    have hH_sub : (empGramian φ τsq ω - 1).IsHermitian := (empGramian_isHermitian φ τsq ω).sub hI
    have hG_eq : empGramian φ τsq ω - 1 = ∑ m : Fin M, X m ω + -1 := by
      rw [hX_sum ω, sub_eq_add_neg]
    have hmin_ge : hH.minEigenvalue - 1 ≤ hH_sub.minEigenvalue := by
      have h1 := hH.le_minEigenvalue_add hI.neg
      rw [hI.minEigenvalue_neg, show hI.maxEigenvalue = 1 from IsHermitian.maxEigenvalue_one] at h1
      linarith [IsHermitian.minEigenvalue_congr hG_eq hH_sub (hH.add hI.neg)]
    have hmax_le : hH_sub.maxEigenvalue ≤ hH.maxEigenvalue - 1 := by
      have h2 := hH.maxEigenvalue_add_le hI.neg
      rw [hI.maxEigenvalue_neg, show hI.minEigenvalue = 1 from IsHermitian.minEigenvalue_one] at h2
      have hc := IsHermitian.minEigenvalue_congr (congrArg Neg.neg hG_eq)
        hH_sub.neg (hH.add hI.neg).neg
      rw [hH_sub.minEigenvalue_neg, (hH.add hI.neg).minEigenvalue_neg] at hc; linarith
    have hnorm_le : ‖empGramian φ τsq ω - 1‖ ≤ δ := by
      rw [hH_sub.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
      have := hH_sub.minEigenvalue_le_maxEigenvalue
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    exact absurd (Set.mem_ofPred_eq.mp hω) (not_lt.mpr hnorm_le)
  have hexp_bound : (N : ℝ) * Real.exp (-δ ^ 2 * 1 / (3 * R)) ≤ ε / 2 := by
    have hlog_le : Real.log (2 * (N : ℝ) / ε) ≤ (M : ℝ) * δ ^ 2 / (3 * Q) := by
      have hmul := mul_le_mul_of_nonneg_right hM_log (by positivity : 0 ≤ δ ^ 2 / (3 * Q))
      rw [show (3 * Q / δ ^ 2) * Real.log (2 * (N : ℝ) / ε) * (δ ^ 2 / (3 * Q)) =
          Real.log (2 * (N : ℝ) / ε) by field_simp [hQ_pos.ne', hδ0.ne']] at hmul
      exact hmul.trans_eq (by ring)
    have hexp_le : Real.exp (-δ ^ 2 * 1 / (3 * R)) ≤ ε / (2 * (N : ℝ)) := by
      rw [show -δ ^ 2 * 1 / (3 * R) = -((M : ℝ) * δ ^ 2 / (3 * Q)) by
        simp only [R]; field_simp [hM_pos.ne', hQ_pos.ne']]
      exact (Real.exp_le_exp.mpr (neg_le_neg hlog_le)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    exact (mul_le_mul_of_nonneg_left hexp_le hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
  calc ρM.real { ω | δ < ‖empGramian φ τsq ω - 1‖ }
        ≤ ρM.real ({ ω | (1 + δ) * 1 ≤ (isHermitian_sum_of_nonneg hX_nonneg ω).maxEigenvalue } ∪
            { ω | (isHermitian_sum_of_nonneg hX_nonneg ω).minEigenvalue ≤ (1 - δ) * 1 }) :=
          measureReal_mono hsub_ev
    _ ≤ ρM.real { ω | (1 + δ) * 1 ≤ (isHermitian_sum_of_nonneg hX_nonneg ω).maxEigenvalue } +
          ρM.real { ω | (isHermitian_sum_of_nonneg hX_nonneg ω).minEigenvalue ≤ (1 - δ) * 1 } :=
        measureReal_union_le _ _
    _ ≤ (Fintype.card (Fin N) : ℝ) * Real.exp (-δ ^ 2 * 1 / (3 * R)) +
          (Fintype.card (Fin N) : ℝ) * Real.exp (-δ ^ 2 * 1 / (3 * R)) := add_le_add hup hlo
    _ ≤ ε / 2 + ε / 2 := by simp only [Fintype.card_fin]; exact add_le_add hexp_bound hexp_bound
    _ = ε := add_halves ε

end GramianConcentration

/-! ### 2. Inverse Gramian Concentration (`lemma:F-chernoff`) -/

section InvGramianConcentration

variable {D : Type*} [MeasurableSpace D]

/-- Inverse empirical Gramian concentration (`lemma:F-chernoff`,
`ls-positive-weights.tex:46-115`). -/
theorem inv_gramian_concentration {μ : Measure D} {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤) {δ ε : ℝ} (hδ0 : 0 < δ) (hδc : δ ≤ c₀_const)
    (hε0 : 0 < ε)
    (hM_log : (6 * (samplingParamQ μ φ τsq).toReal / δ ^ 2) *
      Real.log (2 * (N : ℝ) / ε) ≤ (M : ℝ)) :
    (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
      { ω : Fin M → D |
        ¬ (IsUnit (empGramian φ τsq ω) ∧ ‖(empGramian φ τsq ω)⁻¹ - 1‖ ≤ δ) } ≤ ε := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  let δ' : ℝ := δ / Real.sqrt 2
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hδ'_pos : 0 < δ' := div_pos hδ0 hs2_pos
  have hδ'_lt1 : δ' < 1 := (div_lt_one hs2_pos).mpr
    (lt_of_le_of_lt (hδc.trans c₀_const_lt_one.le) (Real.lt_sqrt_of_sq_lt (by norm_num)))
  have hM_log' : (3 * (samplingParamQ μ φ τsq).toReal / δ' ^ 2) *
      Real.log (2 * (N : ℝ) / ε) ≤ (M : ℝ) := by
    refine le_trans ?_ hM_log
    rw [show 3 * (samplingParamQ μ φ τsq).toReal / δ' ^ 2 =
        6 * (samplingParamQ μ φ τsq).toReal / δ ^ 2 by
      simp only [δ', div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring]
  have hsub : { ω : Fin M → D |
      ¬ (IsUnit (empGramian φ τsq ω) ∧ ‖(empGramian φ τsq ω)⁻¹ - 1‖ ≤ δ) } ⊆
      { ω : Fin M → D | δ' < ‖empGramian φ τsq ω - 1‖ } := by
    intro ω hω; by_contra hnot
    rw [Set.mem_ofPred_eq, not_lt] at hnot
    apply hω
    let G := empGramian φ τsq ω
    have hG_herm : G.IsHermitian := empGramian_isHermitian φ τsq ω
    have h1G : ‖(1 : Matrix (Fin N) (Fin N) ℂ) - G‖ ≤
        δ' * (Matrix.PosDef.one (n := Fin N) (R := ℂ)).isHermitian.minEigenvalue := by
      rw [IsHermitian.minEigenvalue_one, mul_one, norm_sub_rev]; exact hnot
    have hG_pd := Matrix.PosDef.posDef_of_l2_opNorm_sub_le
      (Matrix.PosDef.one (n := Fin N) (R := ℂ)) hG_herm hδ'_lt1 h1G
    have hinv_sub := Matrix.PosDef.l2_opNorm_inv_sub_inv_le
      (Matrix.PosDef.one (n := Fin N) (R := ℂ)) hG_herm hδ'_lt1 h1G
    rw [inv_one, IsHermitian.minEigenvalue_one, one_pow, mul_one] at hinv_sub
    obtain ⟨h1b_pos, h1b_le⟩ := inv_one_sub_div_sqrt_two_le hδc
    have hnorm_le : ‖G⁻¹ - 1‖ ≤ δ := calc
      ‖G⁻¹ - 1‖ ≤ ‖1 - G‖ * (1 - δ')⁻¹ := by simpa [div_eq_mul_inv] using hinv_sub
      _ ≤ δ' * Real.sqrt 2 := mul_le_mul (by rwa [norm_sub_rev]) h1b_le
          (inv_nonneg.mpr h1b_pos.le) hδ'_pos.le
      _ = δ := div_mul_cancel₀ δ hs2_pos.ne'
    exact ⟨hG_pd.isUnit, hnorm_le⟩
  exact (measureReal_mono hsub).trans
    (gramian_concentration hN hM hφ hτ hQ hδ'_pos hδ'_lt1 hε0 hM_log')

/-- Good-event probability lower bound `1 - ε ≤ ℙ[G invertible ∧ ‖G⁻¹ - I‖₂ ≤ δ]`. -/
theorem probReal_inv_gramian_good_ge {μ : Measure D} {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤) {δ ε : ℝ} (hδ0 : 0 < δ) (hδc : δ ≤ c₀_const)
    (hε0 : 0 < ε)
    (hM_log : (6 * (samplingParamQ μ φ τsq).toReal / δ ^ 2) *
      Real.log (2 * (N : ℝ) / ε) ≤ (M : ℝ)) :
    1 - ε ≤ (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
      { ω : Fin M → D |
        IsUnit (empGramian φ τsq ω) ∧ ‖(empGramian φ τsq ω)⁻¹ - 1‖ ≤ δ } := by
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  have hbad : (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
      { ω : Fin M → D |
        IsUnit (empGramian φ τsq ω) ∧ ‖(empGramian φ τsq ω)⁻¹ - 1‖ ≤ δ }ᶜ ≤ ε :=
    inv_gramian_concentration hN hM hφ hτ hQ hδ0 hδc hε0 hM_log
  rw [measureReal_compl (measurableSet_inv_gramian_good hφ hτ.measurable δ), probReal_univ] at hbad
  linarith

end InvGramianConcentration

/-! ### 3. Deterministic Weight Perturbation Bounds (`lemma:deterministic-weight-perturbation`) -/

section DeterministicWeightBounds

variable {D : Type*} [MeasurableSpace D]

private lemma norm_vecMul_dotProduct_le {N : ℕ} (v u : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖(v ᵥ* A) ⬝ᵥ u‖ ≤
      ‖A‖ * Real.sqrt (∑ n : Fin N, ‖v n‖ ^ 2) * Real.sqrt (∑ n : Fin N, ‖u n‖ ^ 2) := by
  let z : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun n ↦ star (v n))
  let y : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 u
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin N) A
  have hinner : inner ℂ z (T y) = (v ᵥ* A) ⬝ᵥ u := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    rw [show star z.ofLp = v from funext fun n ↦ star_star (v n),
      dotProduct_comm, Matrix.dotProduct_mulVec]
  have hz_norm : ‖z‖ = Real.sqrt (∑ n : Fin N, ‖v n‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun n _ ↦ by simp [z])
  have hy_norm : ‖y‖ = Real.sqrt (∑ n : Fin N, ‖u n‖ ^ 2) := by rw [EuclideanSpace.norm_eq]
  calc ‖(v ᵥ* A) ⬝ᵥ u‖ = ‖inner ℂ z (T y)‖ := by rw [hinner]
    _ ≤ ‖z‖ * ‖T y‖ := norm_inner_le_norm z _
    _ ≤ ‖z‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _)
    _ = ‖A‖ * Real.sqrt (∑ n : Fin N, ‖v n‖ ^ 2) * Real.sqrt (∑ n : Fin N, ‖u n‖ ^ 2) := by
        rw [show ‖T‖ = ‖A‖ from Matrix.l2_opNorm_toEuclideanCLM A, hz_norm, hy_norm]; ring

/-- Deterministic absolute and relative weight perturbation bounds
(`lemma:deterministic-weight-perturbation`, `ls-positive-weights.tex:140-223`). -/
theorem deterministic_weight_perturbation {μ : Measure D} {N M : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ}
    {x : Fin M → D} (_hG : IsUnit (empGramian φ τsq x)) (m : Fin M) (hτm : 0 ≤ τsq (x m)) :
    ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ ≤
        ‖(empGramian φ τsq x)⁻¹ - 1‖ * absAmpFactor μ φ Lfn τsq (x m) ∧
      (0 < cosGamma μ φ Lfn (x m) →
        ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ *
          cosGamma μ φ Lfn (x m) ≤
        ‖(empGramian φ τsq x)⁻¹ - 1‖ * ‖refWeight φ Lfn τsq (x m)‖) := by
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) m.2
  have habs : ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ ≤
      ‖(empGramian φ τsq x)⁻¹ - 1‖ * absAmpFactor μ φ Lfn τsq (x m) := by
    by_cases hτ0 : τsq (x m) = 0
    · rw [lsWeights_apply, hτ0, mul_zero, _root_.inv_zero, Complex.ofReal_zero, zero_mul,
        mul_zero, refWeight_eq_zero_of_density_zero φ Lfn hτ0, absAmpFactor_def, hτ0, div_zero,
        sub_zero, norm_zero, mul_zero]
    · have hτ_pos : 0 < τsq (x m) := lt_of_le_of_ne hτm (Ne.symm hτ0)
      let ψ : Fin N → ℂ := fun n ↦ star (φ n (x m))
      have hMw : (M : ℂ) * lsWeights φ Lfn τsq x m =
          (τsq (x m) : ℂ)⁻¹ * ((momentVector φ Lfn ᵥ* (empGramian φ τsq x)⁻¹) ⬝ᵥ ψ) := by
        rw [lsWeights_apply, ← mul_assoc]; congr 1
        rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
        field_simp [Nat.cast_ne_zero.mpr hM_pos.ne', Complex.ofReal_ne_zero.mpr hτ0]
      have hω : refWeight φ Lfn τsq (x m) =
          (τsq (x m) : ℂ)⁻¹ * ((momentVector φ Lfn ᵥ* (1 : Matrix (Fin N) (Fin N) ℂ)) ⬝ᵥ ψ) := by
        rw [refWeight_def, div_eq_inv_mul, Matrix.vecMul_one, rieszRep_eval, star_sum, dotProduct]
        congr 1; exact Finset.sum_congr rfl fun n _ ↦ by simp [ψ, star_mul, mul_comm]
      have hdiff : (M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m) =
          (τsq (x m) : ℂ)⁻¹ * ((momentVector φ Lfn ᵥ* ((empGramian φ τsq x)⁻¹ - 1)) ⬝ᵥ ψ) := by
        rw [hMw, hω, ← mul_sub, ← sub_dotProduct, ← Matrix.vecMul_sub]
      have hbd := norm_vecMul_dotProduct_le (momentVector φ Lfn) ψ ((empGramian φ τsq x)⁻¹ - 1)
      have hψ_norm : Real.sqrt (∑ n : Fin N, ‖ψ n‖ ^ 2) = Real.sqrt (christoffel φ (x m)) := by
        rw [christoffel_def]; exact congrArg Real.sqrt (Finset.sum_congr rfl fun n _ ↦ by simp [ψ])
      rw [← funcOpNorm_eq_norm_momentVector hφ Lfn, hψ_norm] at hbd
      rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le]
      calc (τsq (x m))⁻¹ * ‖(momentVector φ Lfn ᵥ* ((empGramian φ τsq x)⁻¹ - 1)) ⬝ᵥ ψ‖
            ≤ (τsq (x m))⁻¹ * (‖(empGramian φ τsq x)⁻¹ - 1‖ *
                funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ (x m))) :=
              mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hτ_pos.le)
        _ = ‖(empGramian φ τsq x)⁻¹ - 1‖ * absAmpFactor μ φ Lfn τsq (x m) := by
            rw [absAmpFactor_def]; ring
  refine ⟨habs, fun _ ↦ ?_⟩
  calc ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ * cosGamma μ φ Lfn (x m)
        ≤ (‖(empGramian φ τsq x)⁻¹ - 1‖ * absAmpFactor μ φ Lfn τsq (x m)) *
            cosGamma μ φ Lfn (x m) :=
          mul_le_mul_of_nonneg_right habs (cosGamma_nonneg μ φ Lfn (x m))
    _ = ‖(empGramian φ τsq x)⁻¹ - 1‖ * ‖refWeight φ Lfn τsq (x m)‖ := by
        rw [mul_assoc, norm_refWeight_eq_absAmpFactor_mul_cosGamma hφ Lfn hτm]

theorem deterministic_weight_perturbation_rel_div {μ : Measure D} {N M : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ}
    {x : Fin M → D} (hG : IsUnit (empGramian φ τsq x)) (m : Fin M)
    (hτm : 0 < τsq (x m)) (hL : rieszRep φ Lfn (x m) ≠ 0) (hcos : 0 < cosGamma μ φ Lfn (x m)) :
    ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ /
        ‖refWeight φ Lfn τsq (x m)‖ ≤
      ‖(empGramian φ τsq x)⁻¹ - 1‖ / cosGamma μ φ Lfn (x m) := by
  have hω_pos : 0 < ‖refWeight φ Lfn τsq (x m)‖ := norm_pos_iff.mpr (by
    rw [refWeight_def]
    exact div_ne_zero (star_ne_zero.mpr hL) (Complex.ofReal_ne_zero.mpr hτm.ne'))
  exact (div_le_div_iff₀ hω_pos hcos).mpr
    ((deterministic_weight_perturbation hφ Lfn hG m hτm.le).2 hcos)

/-- Good-node deterministic weight bounds (`cor:deterministic-good-node-bounds`,
`ls-positive-weights.tex:229-269`). -/
theorem deterministic_good_node_bounds {μ : Measure D} {N M : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ}
    {x : Fin M → D} (hG : IsUnit (empGramian φ τsq x)) {J σ : ℝ} (hJ : 1 ≤ J) (hσ : 0 < σ)
    (hinv : ‖(empGramian φ τsq x)⁻¹ - 1‖ ≤ σ / Real.sqrt J)
    (m : Fin M) (hτm : 0 ≤ τsq (x m)) :
    (absAmpFactor μ φ Lfn τsq (x m) < Real.sqrt J →
      ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ ≤ σ) ∧
    (J ^ (-(1 / 2 : ℝ)) < cosGamma μ φ Lfn (x m) →
      ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ ≤
        σ * ‖refWeight φ Lfn τsq (x m)‖) := by
  have hJ_pos : 0 < J := by linarith
  have hsJ_pos : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJ_pos
  have hpert := deterministic_weight_perturbation hφ Lfn hG m hτm
  refine ⟨fun hA ↦ ?_, fun hcos ↦ ?_⟩
  · calc ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖
          ≤ ‖(empGramian φ τsq x)⁻¹ - 1‖ * absAmpFactor μ φ Lfn τsq (x m) := hpert.1
      _ ≤ (σ / Real.sqrt J) * Real.sqrt J :=
          mul_le_mul hinv hA.le (absAmpFactor_nonneg hφ Lfn hτm) (div_pos hσ hsJ_pos).le
      _ = σ := div_mul_cancel₀ σ hsJ_pos.ne'
  · have hcos_gt : (Real.sqrt J)⁻¹ < cosGamma μ φ Lfn (x m) := by
      rwa [Real.rpow_neg hJ_pos.le, ← Real.sqrt_eq_rpow] at hcos
    have hmul : ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ *
        (Real.sqrt J)⁻¹ ≤ (σ * ‖refWeight φ Lfn τsq (x m)‖) * (Real.sqrt J)⁻¹ := by
      calc ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ * (Real.sqrt J)⁻¹
            ≤ ‖(M : ℂ) * lsWeights φ Lfn τsq x m - refWeight φ Lfn τsq (x m)‖ *
                cosGamma μ φ Lfn (x m) :=
              mul_le_mul_of_nonneg_left hcos_gt.le (norm_nonneg _)
        _ ≤ ‖(empGramian φ τsq x)⁻¹ - 1‖ * ‖refWeight φ Lfn τsq (x m)‖ :=
              hpert.2 (lt_trans (inv_pos.mpr hsJ_pos) hcos_gt)
        _ ≤ (σ / Real.sqrt J) * ‖refWeight φ Lfn τsq (x m)‖ :=
            mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        _ = (σ * ‖refWeight φ Lfn τsq (x m)‖) * (Real.sqrt J)⁻¹ := by ring
    exact le_of_mul_le_mul_right hmul (inv_pos.mpr hsJ_pos)

end DeterministicWeightBounds

/-! ### 4. Admissible Sample-Size Window (`lemma:admissible-M-window`) -/

section SampleSizeWindow

variable {D : Type*} [MeasurableSpace D]

private lemma neg_log_one_sub_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    -Real.log (1 - r) ≤ 2 * r := by
  have h1r_pos : 0 < 1 - r := by linarith
  rw [← Real.log_inv]
  calc Real.log (1 - r)⁻¹ ≤ (1 - r)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
    _ = r / (1 - r) := by field_simp [h1r_pos.ne']; ring
    _ ≤ r / (1 / 2) := div_le_div_of_nonneg_left hr0 (by norm_num) (by linarith)
    _ = 2 * r := by ring

/-- Admissible sample-size window (`lemma:admissible-M-window`,
`ls-positive-weights.tex:319-433`). -/
theorem admissible_M_window {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤)
    {G_J : Set D} (hG_meas : MeasurableSet G_J)
    {ε β σ J : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) (_hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hJ : 1 ≤ J)
    (hr_le : (samplingMeasure μ τsq).real G_Jᶜ ≤ 1 / 2)
    (hB_ge : 1 ≤ ((samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
      Real.log (2 * (N : ℝ) / ε))
    (hcompat : (14 * (samplingParamQ μ φ τsq).toReal * J *
      (samplingMeasure μ τsq).real G_Jᶜ / σ ^ 2) *
      Real.log (2 * (N : ℝ) / ε) < Real.log (1 / (1 - β))) :
    ∃ M : ℕ, 0 < M ∧
      (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) * Real.log (2 * (N : ℝ) / ε) ≤ (M : ℝ) ∧
      (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
        Real.log (2 * (N : ℝ) / ε) ∧
      1 - β < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
        { ω : Fin M → D | ∀ m : Fin M, ω m ∈ G_J } ∧
      (σ / Real.sqrt J ≤ c₀_const →
        1 - ε ≤ (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
          { ω : Fin M → D | IsUnit (empGramian φ τsq ω) ∧
            ‖(empGramian φ τsq ω)⁻¹ - 1‖ ≤ σ / Real.sqrt J }) := by
  let ρ : Measure D := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  let Q : ℝ := (samplingParamQ μ φ τsq).toReal
  let r_J : ℝ := ρ.real G_Jᶜ
  let B : ℝ := (Q * J / σ ^ 2) * Real.log (2 * (N : ℝ) / ε)
  let M : ℕ := Nat.ceil (6 * B)
  have hM_ge : 6 * B ≤ (M : ℝ) := Nat.le_ceil (6 * B)
  have hM_lt : (M : ℝ) < 6 * B + 1 := Nat.ceil_lt_add_one (by linarith)
  have hM_le : (M : ℝ) ≤ 7 * B := by linarith
  have hM_pos : 0 < M := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hM_ge; norm_num at hM_ge; linarith
  have hM_lo : (6 * Q * J / σ ^ 2) * Real.log (2 * (N : ℝ) / ε) ≤ (M : ℝ) :=
    le_trans (by simp only [B]; ring_nf; exact le_rfl) hM_ge
  have hM_hi : (M : ℝ) ≤ (7 * Q * J / σ ^ 2) * Real.log (2 * (N : ℝ) / ε) :=
    hM_le.trans (by simp only [B]; ring_nf; exact le_rfl)
  let ρM : Measure (Fin M → D) := Measure.pi fun _ : Fin M ↦ ρ
  have hRM_eq : ρM.real { ω : Fin M → D | ∀ m : Fin M, ω m ∈ G_J } = (1 - r_J) ^ M := by
    rw [show { ω : Fin M → D | ∀ m : Fin M, ω m ∈ G_J } =
        Set.pi Set.univ (fun _ : Fin M ↦ G_J) by ext ω; simp,
      measureReal_def, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    congr 1; rw [← measureReal_def]
    have hcomp := measureReal_compl hG_meas (μ := ρ)
    rw [probReal_univ] at hcomp; change ρ.real G_J = 1 - r_J; linarith
  have hRM_gt : 1 - β < ρM.real { ω : Fin M → D | ∀ m : Fin M, ω m ∈ G_J } := by
    rw [hRM_eq]
    by_cases hr0 : r_J = 0
    · simp only [hr0, sub_zero, one_pow]; linarith
    · have hr_pos : 0 < r_J := lt_of_le_of_ne measureReal_nonneg (Ne.symm hr0)
      have h1 : -((M : ℝ) * Real.log (1 - r_J)) ≤ 2 * (M : ℝ) * r_J := by
        linarith [mul_le_mul_of_nonneg_left (neg_log_one_sub_le_two_mul hr_pos.le hr_le)
          (Nat.cast_nonneg M)]
      have h2 : 2 * (M : ℝ) * r_J ≤ 14 * B * r_J := by
        linarith [mul_le_mul_of_nonneg_right hM_le hr_pos.le]
      have hlog_lt : Real.log (1 - β) < Real.log ((1 - r_J) ^ M) := by
        rw [Real.log_pow]
        have hcompat' : 14 * B * r_J < -Real.log (1 - β) := by
          rw [show 14 * B * r_J = (14 * Q * J * r_J / σ ^ 2) * Real.log (2 * (N : ℝ) / ε) by
            simp only [B]; ring, ← Real.log_inv, ← one_div]
          exact hcompat
        linarith
      exact (Real.log_lt_log_iff (sub_pos.mpr hβ1) (pow_pos (by linarith) M)).mp hlog_lt
  refine ⟨M, hM_pos, hM_lo, hM_hi, hRM_gt, fun hδc ↦ ?_⟩
  let δ : ℝ := σ / Real.sqrt J
  have hJ_pos : 0 < J := by linarith
  have hM_log' : (6 * Q / δ ^ 2) * Real.log (2 * (N : ℝ) / ε) ≤ (M : ℝ) :=
    le_trans (by rw [show 6 * Q / δ ^ 2 = 6 * Q * J / σ ^ 2 by
      simp only [δ, div_pow, Real.sq_sqrt hJ_pos.le]; field_simp [hσ.ne']]) hM_lo
  exact probReal_inv_gramian_good_ge hN hM_pos hφ hτ hQ
    (div_pos hσ (Real.sqrt_pos.mpr hJ_pos)) hδc hε0 hM_log'

end SampleSizeWindow

/-! ### 5. Finite-Sample Weight Approximation (`thm:finite-sample-weight-approximation`) -/

section FiniteSampleWeightApprox

/-- Variant selector `⋆ ∈ {rel, abs}` for `thm:finite-sample-weight-approximation`. -/
inductive ApproxVariant : Type
  | rel : ApproxVariant
  | abs : ApproxVariant
  deriving DecidableEq

/-- Amplification factor `Ξ_⋆(x)` (`eq:weight_amplification_class`): `‖ω_{L,ρ}(x)‖` for `.rel`,
`1` for `.abs`. -/
def approxAmpFactor {D : Type*} {N : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (v : ApproxVariant) (x : D) : ℝ :=
  match v with | .rel => ‖refWeight φ Lfn τsq x‖ | .abs => 1

@[simp] lemma approxAmpFactor_rel {D : Type*} {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (x : D) :
    approxAmpFactor φ Lfn τsq .rel x = ‖refWeight φ Lfn τsq x‖ := by rfl

@[simp] lemma approxAmpFactor_abs {D : Type*} {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (x : D) :
    approxAmpFactor φ Lfn τsq .abs x = 1 := by rfl

variable {D : Type*} [MeasurableSpace D]

/-- Variant good-node set `G_J^⋆`. -/
def approxGoodSet (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (v : ApproxVariant) (J : ℝ) : Set D :=
  match v with | .rel => relGoodSet μ φ Lfn J | .abs => absGoodSet μ φ Lfn τsq J

@[simp] lemma approxGoodSet_rel (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    approxGoodSet μ φ Lfn τsq .rel J = relGoodSet μ φ Lfn J := by rfl

@[simp] lemma approxGoodSet_abs (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    approxGoodSet μ φ Lfn τsq .abs J = absGoodSet μ φ Lfn τsq J := by rfl

/-- Variant tail probability `r_J^⋆ = ρ(D \ G_J^⋆)`. -/
def approxTailProb (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (v : ApproxVariant) (J : ℝ) : ℝ :=
  match v with | .rel => relTailProb μ φ Lfn τsq J | .abs => absTailProb μ φ Lfn τsq J

@[simp] lemma approxTailProb_rel (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    approxTailProb μ φ Lfn τsq .rel J = relTailProb μ φ Lfn τsq J := by rfl

@[simp] lemma approxTailProb_abs (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (J : ℝ) :
    approxTailProb μ φ Lfn τsq .abs J = absTailProb μ φ Lfn τsq J := by rfl

lemma approxTailProb_eq_measureReal (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (v : ApproxVariant) (J : ℝ) :
    approxTailProb μ φ Lfn τsq v J =
      (samplingMeasure μ τsq).real (approxGoodSet μ φ Lfn τsq v J)ᶜ := by
  cases v
  · exact relTailProb_def μ φ Lfn τsq J
  · exact absTailProb_def μ φ Lfn τsq J

/-- Unified admissibility predicate for variant `v ∈ {.rel, .abs}`. -/
def IsVariantAdmissible (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) (v : ApproxVariant) : Prop :=
  match v with | .rel => IsRelAdmissible μ φ Lfn τsq | .abs => IsAbsAdmissible μ φ Lfn τsq

@[simp] lemma isVariantAdmissible_rel (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) :
    IsVariantAdmissible μ φ Lfn τsq .rel = IsRelAdmissible μ φ Lfn τsq := by rfl

@[simp] lemma isVariantAdmissible_abs (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) :
    IsVariantAdmissible μ φ Lfn τsq .abs = IsAbsAdmissible μ φ Lfn τsq := by rfl

private lemma measurableSet_approxGoodSet {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτm : Measurable τsq) (v : ApproxVariant) (J : ℝ) :
    MeasurableSet (approxGoodSet μ φ Lfn τsq v J) := by
  cases v
  · exact measurableSet_relGoodSet hφ Lfn J
  · exact measurableSet_absGoodSet hφ Lfn hτm J

private lemma isVariantAdmissible_spec {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} {τsq : D → ℝ} {v : ApproxVariant}
    (h : IsVariantAdmissible μ φ Lfn τsq v) :
    samplingParamQ μ φ τsq ≠ ⊤ ∧
      Tendsto (fun J : ℝ ↦ J * approxTailProb μ φ Lfn τsq v J) atTop (𝓝 0) := by
  cases v
  · rwa [isVariantAdmissible_rel, isRelAdmissible_def] at h
  · rwa [isVariantAdmissible_abs, isAbsAdmissible_def] at h

/-- **Finite-sample weight approximation theorem** (`thm:finite-sample-weight-approximation`,
`preliminaries.tex:629-667`, `ls-positive-weights.tex:445-602`), unified over `ApproxVariant`. -/
theorem finite_sample_weight_approx {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (v : ApproxVariant) (h_adm : IsVariantAdmissible μ φ Lfn τsq v)
    {σ ξ : ℝ} (hσ : 0 < σ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
      (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
        Real.log (4 * (N : ℝ) / ξ) ≤ (M : ℝ) ∧
      (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
        Real.log (4 * (N : ℝ) / ξ) ∧
      1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
        { ω : Fin M → D |
          IsUnit (empGramian φ τsq ω) ∧
          IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
          ∀ m : Fin M,
            ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤
              σ * approxAmpFactor φ Lfn τsq v (ω m) } := by
  obtain ⟨hQ, htend⟩ := isVariantAdmissible_spec h_adm
  let Q : ℝ := (samplingParamQ μ φ τsq).toReal
  have hQ_pos : 0 < Q :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hN) (samplingParamQ_ge_dim_toReal hφ hτ hQ)
  have hlog4_pos : 0 < Real.log (4 * (N : ℝ) / ξ) := Real.log_pos (by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; rw [one_lt_div hξ0]; linarith)
  have hlog_beta_pos : 0 < Real.log (1 / (1 - ξ / 2)) :=
    Real.log_pos (by rw [one_lt_div (by linarith : 0 < 1 - ξ / 2)]; linarith)
  let J_min : ℝ :=
    max 1 (max (σ ^ 2 / c₀_const ^ 2) (σ ^ 2 / (Q * Real.log (4 * (N : ℝ) / ξ))))
  let thresh : ℝ :=
    min (1 / 2) (Real.log (1 / (1 - ξ / 2)) / ((14 * Q / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ)))
  have hthresh_pos : 0 < thresh := lt_min (by norm_num)
    (div_pos hlog_beta_pos (mul_pos (div_pos (by positivity) (sq_pos_of_pos hσ)) hlog4_pos))
  obtain ⟨J, hJ_ge, hJr_lt⟩ :=
    ((eventually_ge_atTop J_min).and (htend.eventually (Iio_mem_nhds hthresh_pos))).exists
  have hJ1 : 1 ≤ J := le_trans (le_max_left _ _) hJ_ge
  have hJ_c0 : σ ^ 2 / c₀_const ^ 2 ≤ J :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJ_ge
  have hJ_B : σ ^ 2 / (Q * Real.log (4 * (N : ℝ) / ξ)) ≤ J :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hJ_ge
  have hJ_pos : 0 < J := by linarith
  have hr_le : (samplingMeasure μ τsq).real (approxGoodSet μ φ Lfn τsq v J)ᶜ ≤ 1 / 2 := by
    rw [← approxTailProb_eq_measureReal]
    have hr_nn : 0 ≤ approxTailProb μ φ Lfn τsq v J := by
      rw [approxTailProb_eq_measureReal]; exact measureReal_nonneg
    exact (le_mul_of_one_le_left hr_nn hJ1).trans (lt_of_lt_of_le hJr_lt (min_le_left _ _)).le
  have h2N_eq : 2 * (N : ℝ) / (ξ / 2) = 4 * (N : ℝ) / ξ := by ring
  have hB_ge : 1 ≤ (Q * J / σ ^ 2) * Real.log (2 * (N : ℝ) / (ξ / 2)) := by
    rw [h2N_eq, show (Q * J / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) =
      (Q * J * Real.log (4 * (N : ℝ) / ξ)) / σ ^ 2 by ring]
    exact (one_le_div (sq_pos_of_pos hσ)).mpr
      (((div_le_iff₀ (mul_pos hQ_pos hlog4_pos)).mp hJ_B).trans_eq (by ring))
  have hcompat : (14 * Q * J *
      (samplingMeasure μ τsq).real (approxGoodSet μ φ Lfn τsq v J)ᶜ / σ ^ 2) *
      Real.log (2 * (N : ℝ) / (ξ / 2)) < Real.log (1 / (1 - ξ / 2)) := by
    rw [h2N_eq, ← approxTailProb_eq_measureReal]
    have hden_pos : 0 < (14 * Q / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) :=
      mul_pos (div_pos (by positivity) (sq_pos_of_pos hσ)) hlog4_pos
    exact lt_of_eq_of_lt (by ring)
      ((lt_div_iff₀ hden_pos).mp (lt_of_lt_of_le hJr_lt (min_le_right _ _)))
  have hG_meas := measurableSet_approxGoodSet hφ Lfn hτ.measurable v J
  obtain ⟨M, hM_pos, hM_lo, hM_hi, hRM_gt, hSM_imp⟩ :=
    admissible_M_window hN hφ hτ hQ hG_meas (by linarith) (by linarith) (by linarith) (by linarith)
      hσ hJ1 hr_le hB_ge hcompat
  have hσ_c0 : σ / Real.sqrt J ≤ c₀_const := by
    have h2 : σ ^ 2 ≤ (Real.sqrt J * c₀_const) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hJ_pos.le]
      exact (div_le_iff₀ (sq_pos_of_pos c₀_const_pos)).mp hJ_c0
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hJ_pos)).mpr
      (((sq_le_sq₀ hσ.le (mul_nonneg (Real.sqrt_nonneg _) c₀_const_pos.le)).mp h2).trans_eq
        (mul_comm _ _))
  have hSM_ge := hSM_imp hσ_c0
  rw [h2N_eq] at hM_lo hM_hi
  let ρM : Measure (Fin M → D) := Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  let RM : Set (Fin M → D) := { ω | ∀ m : Fin M, ω m ∈ approxGoodSet μ φ Lfn τsq v J }
  let SM : Set (Fin M → D) :=
    { ω | IsUnit (empGramian φ τsq ω) ∧ ‖(empGramian φ τsq ω)⁻¹ - 1‖ ≤ σ / Real.sqrt J }
  have hRM_meas : MeasurableSet RM := by
    rw [show RM = Set.pi Set.univ (fun _ : Fin M ↦ approxGoodSet μ φ Lfn τsq v J) by
      ext ω; simp [RM]]
    exact MeasurableSet.univ_pi fun _ ↦ hG_meas
  have hSM_meas := measurableSet_inv_gramian_good hφ hτ.measurable (σ / Real.sqrt J) (M := M)
  have hinter_gt : 1 - ξ < ρM.real (RM ∩ SM) := by
    have hcomp_lt : ρM.real (RM ∩ SM)ᶜ < ξ := by
      rw [Set.compl_inter RM SM]
      have h1 : ρM.real RMᶜ < ξ / 2 := by rw [measureReal_compl hRM_meas, probReal_univ]; linarith
      have h2 : ρM.real SMᶜ ≤ ξ / 2 := by rw [measureReal_compl hSM_meas, probReal_univ]; linarith
      exact (measureReal_union_le _ _).trans_lt ((add_lt_add_of_lt_of_le h1 h2).trans_eq
        (add_halves ξ))
    rw [measureReal_compl (hRM_meas.inter hSM_meas), probReal_univ] at hcomp_lt; linarith
  have hsub : RM ∩ SM ⊆ { ω : Fin M → D |
      IsUnit (empGramian φ τsq ω) ∧ IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
      ∀ m : Fin M, ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤
        σ * approxAmpFactor φ Lfn τsq v (ω m) } := by
    rintro ω ⟨hωR, hωS⟩
    refine ⟨hωS.1, isExactOnV_lsWeights Lfn hωS.1, fun m ↦ ?_⟩
    have hdet := deterministic_good_node_bounds hφ Lfn hωS.1 hJ1 hσ hωS.2 m (hτ.nonneg (ω m))
    cases v
    · exact hdet.2 ((mem_relGoodSet_iff μ φ Lfn J (ω m)).mp (hωR m))
    · simpa only [approxAmpFactor_abs, mul_one] using
        hdet.1 ((mem_absGoodSet_iff μ φ Lfn τsq J (ω m)).mp (hωR m))
  exact ⟨J, hJ1, M, hM_pos, hM_lo, hM_hi, lt_of_lt_of_le hinter_gt (measureReal_mono hsub)⟩

/-- Relative finite-sample weight approximation (`thm:finite-sample-weight-approximation`,
`⋆ = rel`). -/
theorem finite_sample_weight_approx_rel {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (h_adm : IsRelAdmissible μ φ Lfn τsq)
    {σ ξ : ℝ} (hσ : 0 < σ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
      (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) ≤ (M : ℝ) ∧
      (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) ∧
      1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
        { ω : Fin M → D | IsUnit (empGramian φ τsq ω) ∧ IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
          ∀ m : Fin M, ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤
            σ * ‖refWeight φ Lfn τsq (ω m)‖ } :=
  finite_sample_weight_approx hN hφ Lfn hτ .rel h_adm hσ hξ0 hξ1

/-- Absolute finite-sample weight approximation (`thm:finite-sample-weight-approximation`,
`⋆ = abs`). -/
theorem finite_sample_weight_approx_abs {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (h_adm : IsAbsAdmissible μ φ Lfn τsq)
    {σ ξ : ℝ} (hσ : 0 < σ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
      (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) ≤ (M : ℝ) ∧
      (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) ∧
      1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
        { ω : Fin M → D | IsUnit (empGramian φ τsq ω) ∧ IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
          ∀ m : Fin M, ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤ σ } := by
  simpa only [approxAmpFactor_abs, mul_one] using
    finite_sample_weight_approx hN hφ Lfn hτ .abs h_adm hσ hξ0 hξ1

end FiniteSampleWeightApprox

end Papers.arxiv_2609_09506

end
