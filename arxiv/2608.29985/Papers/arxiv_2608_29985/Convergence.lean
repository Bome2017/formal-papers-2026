module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhdomi, Davod Khojasteh Salkuyeh,
   "A variant of the block preconditioner for indefinite complex symmetric linear systems",
   arXiv:2608.29985, https://arxiv.org/abs/2608.29985. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29985/README.md.
-/

public import Papers.arxiv_2608_29985.QuadraticBounds

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Convergence Analysis and Parameter Invariance of the VBP Iteration

This module formalizes the complex eigenpair Schur reduction, Rayleigh-quotient eigenvalue
characterization, global convergence criterion, sharp spectral-radius equivalence, extremal
eigenvalue and singular-value sufficient criteria, and `γ`-invariance of the spectrum from
Section 2 of Mehdi Makhdomi and Davod Khojasteh Salkuyeh, *A variant of the block preconditioner
for indefinite complex symmetric linear systems* (`arXiv:2608.29985v1`,
https://arxiv.org/abs/2608.29985), under standard Lean axioms.

## Main declarations

- **Complex eigenpair reduction and Rayleigh formula**:
  `vbpIterMatrix_mulVec_eq_smul_iff_system`, `vbpIterMatrix_mulVec_eq_smul_iff_schur`,
  `vbpIterMatrix_eigenpair_fst_ne_zero`, `schur_pencil_quadForm_eq`,
  `vbpIterMatrix_eigenvalue_eq_rayleigh`.
- **Realness and spectral enclosure**:
  `rayleigh_shift_ratio_lt_one`, `abs_rayleigh_shift_ratio_lt_one_iff`,
  `vbpIterMatrix_eigenvalue_im_eq_zero_and_re_le_one`,
  `vbpIterMatrix_eigenvalue_norm_lt_one_of_cond`.
- **Global convergence and sharp equivalence**:
  `existsUnique_cslBlockMatrix_mulVec_eq`, `existsUnique_cslComplexMatrix_mulVec_eq`,
  `vbpStep_forall_tendsto_iff_spectralRadius_lt_one`,
  `vbpIterMatrix_spectralRadius_lt_one_and_tendsto`, `tendsto_vbpStep_complex_iterate`,
  `vbpIterMatrix_spectralRadius_lt_one_iff`, `vbpStep_forall_tendsto_iff`.
- **Extremal eigenvalue and singular-value criteria**:
  `vbp_cond_of_maxEigenvalue_sub_minEigenvalue_lt`,
  `vbpIterMatrix_spectralRadius_lt_one_of_eigenvalue_bound`, `vbpSingularBeta`,
  `vbpSingularBeta_def`, `vbp_cond_of_max_zero_vbpSingularBeta_lt`,
  `vbpIterMatrix_spectralRadius_lt_one_of_singular_bound`.
- **Invariance with respect to `γ`**:
  `charpoly_vbpPrecond_inv_mul_cslBlockMatrix_eq`,
  `spectrum_real_vbpPrecond_inv_mul_cslBlockMatrix_eq`,
  `spectrum_complex_vbpPrecond_inv_mul_cslBlockMatrix_eq`,
  `spectrum_complex_vbpIterMatrix_eq`, `spectralRadius_vbpIterMatrix_eq`.

## Source correspondence

Corresponds to `VBP.tex`, Section 2:
- Theorem 1 and Equations `\label{cond1}`, `\label{A8}` (lines 321--378):
  `existsUnique_cslBlockMatrix_mulVec_eq`, `existsUnique_cslComplexMatrix_mulVec_eq`,
  `vbpStep_forall_tendsto_iff_spectralRadius_lt_one`,
  `vbpIterMatrix_mulVec_eq_smul_iff_system`, `vbpIterMatrix_mulVec_eq_smul_iff_schur`,
  `vbpIterMatrix_eigenpair_fst_ne_zero`, `schur_pencil_quadForm_eq`,
  `vbpIterMatrix_eigenvalue_eq_rayleigh`, `vbpIterMatrix_spectralRadius_lt_one_and_tendsto`,
  `tendsto_vbpStep_complex_iterate`, `vbpIterMatrix_spectralRadius_lt_one_iff`,
  `vbpStep_forall_tendsto_iff`.
- Remark 1 (lines 379--395):
  `vbpIterMatrix_eigenvalue_im_eq_zero_and_re_le_one`,
  `vbpIterMatrix_eigenvalue_norm_lt_one_of_cond`,
  `vbp_cond_of_maxEigenvalue_sub_minEigenvalue_lt`,
  `vbpIterMatrix_spectralRadius_lt_one_of_eigenvalue_bound`, `vbpSingularBeta`,
  `vbp_cond_of_max_zero_vbpSingularBeta_lt`,
  `vbpIterMatrix_spectralRadius_lt_one_of_singular_bound`.
- Invariance with respect to `\gamma` (line 396):
  `charpoly_vbpPrecond_inv_mul_cslBlockMatrix_eq`,
  `spectrum_real_vbpPrecond_inv_mul_cslBlockMatrix_eq`,
  `spectrum_complex_vbpPrecond_inv_mul_cslBlockMatrix_eq`,
  `spectrum_complex_vbpIterMatrix_eq`, `spectralRadius_vbpIterMatrix_eq`.

## Formalization Notes

None.
-/

public section

namespace Matrix
export PaperLib.Matrix (maxSingularValue frobNorm)
end Matrix

namespace Papers.arxiv_2608_29985

open Matrix PaperLib.Matrix Filter Polynomial
open scoped NNReal ENNReal Topology MatrixOrder

/-! ### 1. Complex eigenpair reduction and Rayleigh-quotient formula -/

section ComplexEigenpairReduction
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private lemma map_ofReal_mul (A B : Matrix I I ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma vbpRemainder_map_ofReal_mulVec (W T : Matrix I I ℝ) (α γ : ℝ) (x y : I → ℂ) :
    ((vbpRemainder W T α γ).map Complex.ofReal) *ᵥ Sum.elim x y =
      Sum.elim (((α • 1 - γ • W ^ 2).map Complex.ofReal) *ᵥ x +
        ((W - γ • (W * T)).map Complex.ofReal) *ᵥ y) (0 : I → ℂ) := by
  rw [vbpRemainder_def, fromBlocks_map, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1; ext i; simp

private lemma vbpPrecond_map_ofReal_mulVec (W T : Matrix I I ℝ) (α γ : ℝ) (x y : I → ℂ) :
    ((vbpPrecond W T α γ).map Complex.ofReal) *ᵥ Sum.elim x y =
      Sum.elim (((T + α • 1 - γ • W ^ 2).map Complex.ofReal) *ᵥ x +
        ((-(γ • (W * T))).map Complex.ofReal) *ᵥ y)
        ((W.map Complex.ofReal) *ᵥ x + (T.map Complex.ofReal) *ᵥ y) := by
  rw [vbpPrecond_def, fromBlocks_map, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Block-system characterization of complex eigenpairs of `vbpIterMatrix W T α γ`: when `T` is
symmetric positive definite and `0 ≤ α`, `((vbpIterMatrix W T α γ).map Complex.ofReal) *ᵥ
Sum.elim x y = μ • Sum.elim x y` is equivalent to the coupled block system
`R_VBP *ᵥ [x; y] = μ • (P_VBP *ᵥ [x; y])`. -/
theorem vbpIterMatrix_mulVec_eq_smul_iff_system {W T : Matrix I I ℝ} {α : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) (γ : ℝ) (μ : ℂ) (x y : I → ℂ) :
    ((vbpIterMatrix W T α γ).map Complex.ofReal) *ᵥ Sum.elim x y = μ • Sum.elim x y ↔
      (((α • 1 - γ • W ^ 2).map Complex.ofReal) *ᵥ x +
          ((W - γ • (W * T)).map Complex.ofReal) *ᵥ y =
        μ • (((T + α • 1 - γ • W ^ 2).map Complex.ofReal) *ᵥ x +
          ((-(γ • (W * T))).map Complex.ofReal) *ᵥ y)) ∧
      0 = μ • ((W.map Complex.ofReal) *ᵥ x + (T.map Complex.ofReal) *ᵥ y) := by
  have hdet : IsUnit ((vbpPrecond W T α γ).map Complex.ofReal).det :=
    ((vbpPrecond W T α γ).map Complex.ofReal).isUnit_iff_isUnit_det.mp
      (isUnit_map_ofReal_iff.mpr (isUnit_vbpPrecond hT hα))
  have hgen : ((vbpIterMatrix W T α γ).map Complex.ofReal) *ᵥ Sum.elim x y = μ • Sum.elim x y ↔
      ((vbpRemainder W T α γ).map Complex.ofReal) *ᵥ Sum.elim x y =
        μ • (((vbpPrecond W T α γ).map Complex.ofReal) *ᵥ Sum.elim x y) := by
    rw [vbpIterMatrix_def, ← splittingIterMatrix_map_ofReal (isUnit_vbpPrecond hT hα),
      splittingIterMatrix_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congr_arg (((vbpPrecond W T α γ).map Complex.ofReal) *ᵥ ·) h
      rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul,
        mulVec_smul] at hmul
    · have hmul := congr_arg (((vbpPrecond W T α γ).map Complex.ofReal)⁻¹ *ᵥ ·) h
      rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hmul
  rw [hgen, vbpRemainder_map_ofReal_mulVec, vbpPrecond_map_ofReal_mulVec]
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply]

private lemma schur_block_elimination_identity (W T : Matrix I I ℝ) (hT : T.PosDef)
    (α γ : ℝ) (μ : ℂ) (x : I → ℂ) :
    let y : I → ℂ := -((T⁻¹.map Complex.ofReal) *ᵥ ((W.map Complex.ofReal) *ᵥ x))
    (((α • 1 - γ • W ^ 2).map Complex.ofReal) *ᵥ x +
        ((W - γ • (W * T)).map Complex.ofReal) *ᵥ y =
      μ • (((T + α • 1 - γ • W ^ 2).map Complex.ofReal) *ᵥ x +
        ((-(γ • (W * T))).map Complex.ofReal) *ᵥ y)) ↔
    (α : ℂ) • x - ((W * T⁻¹ * W).map Complex.ofReal) *ᵥ x =
      μ • (((T + α • 1).map Complex.ofReal) *ᵥ x) := by
  intro y
  have hTdet : IsUnit (T.map Complex.ofReal).det :=
    (T.map Complex.ofReal).isUnit_iff_isUnit_det.mp (isUnit_map_ofReal_iff.mpr hT.isUnit)
  have hTy : (T.map Complex.ofReal) *ᵥ y = -((W.map Complex.ofReal) *ᵥ x) := by
    dsimp only [y]
    rw [mulVec_neg, mulVec_mulVec, ← inv_map_ofReal hT.isUnit,
      mul_nonsing_inv _ hTdet, one_mulVec]
  have hWy : (W.map Complex.ofReal) *ᵥ y = -(((W * T⁻¹ * W).map Complex.ofReal) *ᵥ x) := by
    dsimp only [y]
    rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← map_ofReal_mul, ← map_ofReal_mul,
      Matrix.mul_assoc]
  have hWTy : ((-(γ • (W * T))).map Complex.ofReal) *ᵥ y =
      ((γ • W ^ 2).map Complex.ofReal) *ᵥ x := by
    have h1 : (-(γ • (W * T))).map Complex.ofReal =
        -((γ : ℂ) • (W.map Complex.ofReal * T.map Complex.ofReal)) := by
      ext i j; simp [Matrix.mul_apply]
    have h2 : ((γ • W ^ 2).map Complex.ofReal) *ᵥ x =
        (γ : ℂ) • ((W.map Complex.ofReal) *ᵥ ((W.map Complex.ofReal) *ᵥ x)) := by
      ext i; simp [sq, Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
        mul_assoc]
    rw [h1, neg_mulVec, smul_mulVec, ← mulVec_mulVec, hTy, mulVec_neg, smul_neg, neg_neg, h2]
  have hA : ((α • 1 - γ • W ^ 2).map Complex.ofReal) *ᵥ x =
      (α : ℂ) • x - ((γ • W ^ 2).map Complex.ofReal) *ᵥ x := by
    ext i; simp [apply_ite Complex.ofReal, Matrix.one_apply, mulVec, dotProduct, sub_mul,
      Finset.sum_sub_distrib]
  have hB : ((W - γ • (W * T)).map Complex.ofReal) *ᵥ y =
      (W.map Complex.ofReal) *ᵥ y + ((-(γ • (W * T))).map Complex.ofReal) *ᵥ y := by
    ext i; simp [mulVec, dotProduct, sub_eq_add_neg, add_mul, Finset.sum_add_distrib]
  have hC : ((T + α • 1 - γ • W ^ 2).map Complex.ofReal) *ᵥ x =
      ((T + α • 1).map Complex.ofReal) *ᵥ x - ((γ • W ^ 2).map Complex.ofReal) *ᵥ x := by
    ext i; simp [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [hA, hB, hWy, hWTy, hC]
  have hl : (α : ℂ) • x - ((γ • W ^ 2).map Complex.ofReal) *ᵥ x +
      (-(((W * T⁻¹ * W).map Complex.ofReal) *ᵥ x) + ((γ • W ^ 2).map Complex.ofReal) *ᵥ x) =
      (α : ℂ) • x - ((W * T⁻¹ * W).map Complex.ofReal) *ᵥ x := by abel
  have hr : ((T + α • 1).map Complex.ofReal) *ᵥ x - ((γ • W ^ 2).map Complex.ofReal) *ᵥ x +
      ((γ • W ^ 2).map Complex.ofReal) *ᵥ x = ((T + α • 1).map Complex.ofReal) *ᵥ x := by abel
  rw [hl, hr]

/-- Schur-complement eigenpair equivalence for nonzero complex eigenvalues `μ ≠ 0` of
`vbpIterMatrix W T α γ`: `[x; y]` is a `μ`-eigenvector if and only if `y = -T⁻¹ W x` and
`(α I - W T⁻¹ W) x = μ (T + α I) x`. -/
theorem vbpIterMatrix_mulVec_eq_smul_iff_schur {W T : Matrix I I ℝ} {α : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) (γ : ℝ) {μ : ℂ} (hμ : μ ≠ 0) (x y : I → ℂ) :
    ((vbpIterMatrix W T α γ).map Complex.ofReal) *ᵥ Sum.elim x y = μ • Sum.elim x y ↔
      y = -((T⁻¹.map Complex.ofReal) *ᵥ ((W.map Complex.ofReal) *ᵥ x)) ∧
        (α : ℂ) • x - ((W * T⁻¹ * W).map Complex.ofReal) *ᵥ x =
          μ • (((T + α • 1).map Complex.ofReal) *ᵥ x) := by
  rw [vbpIterMatrix_mulVec_eq_smul_iff_system hT hα γ μ x y]
  have hTdet : IsUnit (T.map Complex.ofReal).det :=
    (T.map Complex.ofReal).isUnit_iff_isUnit_det.mp (isUnit_map_ofReal_iff.mpr hT.isUnit)
  have hsecond : 0 = μ • ((W.map Complex.ofReal) *ᵥ x + (T.map Complex.ofReal) *ᵥ y) ↔
      y = -((T⁻¹.map Complex.ofReal) *ᵥ ((W.map Complex.ofReal) *ᵥ x)) := by
    rw [eq_comm, smul_eq_zero, or_iff_right hμ, add_eq_zero_iff_eq_neg]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congr_arg ((T.map Complex.ofReal)⁻¹ *ᵥ ·) h
      rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hTdet, one_mulVec,
        inv_map_ofReal hT.isUnit, ← mulVec_mulVec] at hmul
      exact neg_eq_iff_eq_neg.mp hmul.symm
    · rw [h, mulVec_neg, mulVec_mulVec, ← inv_map_ofReal hT.isUnit,
        mul_nonsing_inv _ hTdet, one_mulVec, neg_neg]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hy, hschur⟩ ↦ ?_⟩
  · have hy := hsecond.mp h2; subst hy
    exact ⟨rfl, (schur_block_elimination_identity W T hT α γ μ x).mp h1⟩
  · subst hy
    exact ⟨(schur_block_elimination_identity W T hT α γ μ x).mpr hschur, hsecond.mpr rfl⟩

/-- For any nonzero complex eigenvalue `μ ≠ 0` and eigenvector `u ≠ 0` of
`vbpIterMatrix W T α γ`, the first block `x = u ∘ Sum.inl` is nonzero,
`u ∘ Sum.inr = -T⁻¹ W x`, and `(α I - W T⁻¹ W) x = μ (T + α I) x`. -/
theorem vbpIterMatrix_eigenpair_fst_ne_zero {W T : Matrix I I ℝ} {α : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) (γ : ℝ) {μ : ℂ} (hμ : μ ≠ 0)
    {u : I ⊕ I → ℂ} (hu : u ≠ 0)
    (heig : ((vbpIterMatrix W T α γ).map Complex.ofReal) *ᵥ u = μ • u) :
    u ∘ Sum.inl ≠ 0 ∧
      u ∘ Sum.inr = -((T⁻¹.map Complex.ofReal) *ᵥ ((W.map Complex.ofReal) *ᵥ (u ∘ Sum.inl))) ∧
      (α : ℂ) • (u ∘ Sum.inl) - ((W * T⁻¹ * W).map Complex.ofReal) *ᵥ (u ∘ Sum.inl) =
        μ • (((T + α • 1).map Complex.ofReal) *ᵥ (u ∘ Sum.inl)) := by
  rw [← Sum.elim_comp_inl_inr u] at heig
  obtain ⟨hy, hschur⟩ :=
    (vbpIterMatrix_mulVec_eq_smul_iff_schur hT hα γ hμ (u ∘ Sum.inl) (u ∘ Sum.inr)).mp heig
  refine ⟨fun hx0 ↦ hu ?_, hy, hschur⟩
  have hy0 : u ∘ Sum.inr = 0 := by simp [hy, hx0]
  ext (i | i)
  · exact congr_fun hx0 i
  · exact congr_fun hy0 i

/-- Inner-product identity `α ‖x‖² - x^* W T⁻¹ W x = μ (α ‖x‖² + x^* T x)` obtained by pairing the
Schur-reduced eigenpair equation with `star x`. -/
theorem schur_pencil_quadForm_eq {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef)
    (α : ℝ) (μ : ℂ) (x : I → ℂ)
    (hschur : (α : ℂ) • x - ((W * T⁻¹ * W).map Complex.ofReal) *ᵥ x =
      μ • (((T + α • 1).map Complex.ofReal) *ᵥ x)) :
    ((α * complexNormSq x - complexQuadForm (W * T⁻¹ * W) x : ℝ) : ℂ) =
      μ * ((α * complexNormSq x + complexQuadForm T x : ℝ) : ℂ) := by
  have hdot := congr_arg (star x ⬝ᵥ ·) hschur
  have hTα : star x ⬝ᵥ (((T + α • 1).map Complex.ofReal) *ᵥ x) =
      (complexQuadForm (T + α • 1) x : ℂ) :=
    (hT.isHermitian.isSymm.add (isSymm_one.smul α)).star_dotProduct_map_ofReal_mulVec_eq_ofReal x
  have hTα_quad : complexQuadForm (T + α • 1) x = α * complexNormSq x + complexQuadForm T x := by
    have hsplit : star x ⬝ᵥ (((T + α • 1).map Complex.ofReal) *ᵥ x) =
        star x ⬝ᵥ ((T.map Complex.ofReal) *ᵥ x) + (α : ℂ) * (star x ⬝ᵥ x) := by
      have hmap : ((T + α • 1).map Complex.ofReal) *ᵥ x =
          (T.map Complex.ofReal) *ᵥ x + (α : ℂ) • x := by
        ext i; simp [apply_ite Complex.ofReal, Matrix.one_apply, mulVec, dotProduct, add_mul,
          Finset.sum_add_distrib]
      rw [hmap, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hre := congr_arg Complex.re hsplit
    rw [hTα, Complex.ofReal_re, Complex.add_re, star_dotProduct_self_eq_ofReal_complexNormSq,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← complexQuadForm_def T x] at hre
    linarith
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_ofReal_complexNormSq,
    (isSymm_mul_inv_mul_of_isSymm hW hT).star_dotProduct_map_ofReal_mulVec_eq_ofReal x,
    dotProduct_smul, smul_eq_mul, hTα, hTα_quad] at hdot
  push_cast at hdot ⊢; exact hdot

/-- Exact Rayleigh-quotient formula for every nonzero complex eigenvalue `μ ≠ 0` of
`vbpIterMatrix W T α γ`: normalizing `x = u ∘ Sum.inl` to a Euclidean unit vector
`xhat = ‖x‖⁻¹ • x` yields `μ = ((α - xhat^* W T⁻¹ W xhat) / (α + xhat^* T xhat) : ℝ)`. -/
theorem vbpIterMatrix_eigenvalue_eq_rayleigh {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ) {μ : ℂ} (hμ : μ ≠ 0)
    {u : I ⊕ I → ℂ} (hu : u ≠ 0)
    (heig : ((vbpIterMatrix W T α γ).map Complex.ofReal) *ᵥ u = μ • u) :
    let x : I → ℂ := u ∘ Sum.inl
    let xhat : EuclideanSpace ℂ I := (‖WithLp.toLp 2 x‖)⁻¹ • WithLp.toLp 2 x
    ‖xhat‖ = 1 ∧
      μ = (((α - complexQuadForm (W * T⁻¹ * W) xhat.ofLp) /
        (α + complexQuadForm T xhat.ofLp) : ℝ) : ℂ) := by
  intro x xhat
  obtain ⟨hx_ne, _, hschur⟩ := vbpIterMatrix_eigenpair_fst_ne_zero hT hα.le γ hμ hu heig
  have hxhat_norm : ‖xhat‖ = 1 := by
    dsimp only [xhat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 ↦ hx_ne (congr_arg WithLp.ofLp h0))]
  have hschur_hat : (α : ℂ) • xhat.ofLp - ((W * T⁻¹ * W).map Complex.ofReal) *ᵥ xhat.ofLp =
      μ • (((T + α • 1).map Complex.ofReal) *ᵥ xhat.ofLp) := by
    have hof : xhat.ofLp = ((‖(WithLp.toLp 2 x : EuclideanSpace ℂ I)‖ : ℂ))⁻¹ • x := by
      ext i; simp [xhat]
    rw [hof, smul_comm, mulVec_smul, mulVec_smul, smul_comm μ, ← smul_sub, hschur]
  have hquad := schur_pencil_quadForm_eq hW hT α μ xhat.ofLp hschur_hat
  have hxhat_sq : complexNormSq xhat.ofLp = 1 := by
    rw [complexNormSq_ofLp_eq_norm_sq, hxhat_norm, one_pow]
  simp only [hxhat_sq, mul_one] at hquad
  have hc_pos : 0 < complexQuadForm T xhat.ofLp :=
    complexQuadForm_pos_of_norm_eq_one hT hxhat_norm
  refine ⟨hxhat_norm, ?_⟩
  rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (by linarith))]
  exact hquad.symm

end ComplexEigenpairReduction

/-! ### 2. Realness and `(-1, 1)` spectral enclosure -/

section EigenvalueRealnessAndBounds
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- If `0 < α`, `0 ≤ b`, and `0 < c`, then `(α - b) / (α + c) < 1`. -/
theorem rayleigh_shift_ratio_lt_one {α b c : ℝ} (hα : 0 < α) (hb : 0 ≤ b) (hc : 0 < c) :
    (α - b) / (α + c) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

/-- For `0 < α`, `0 ≤ b`, and `0 < c`, `|(α - b) / (α + c)| < 1` holds if and only if
`(b - c) / 2 < α`. -/
theorem abs_rayleigh_shift_ratio_lt_one_iff {α b c : ℝ} (hα : 0 < α) (hb : 0 ≤ b) (hc : 0 < c) :
    |(α - b) / (α + c)| < 1 ↔ (b - c) / 2 < α := by
  have hden : 0 < α + c := by linarith
  rw [abs_lt, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨fun ⟨hlo, _⟩ ↦ by linarith, fun hcond ↦ ⟨by linarith, by linarith⟩⟩

/-- Every complex eigenvalue `μ` of `(vbpIterMatrix W T α γ).map Complex.ofReal` is real
(`μ.im = 0`) and satisfies `μ.re ≤ 1` whenever `W` is symmetric, `T` is symmetric positive
definite, and `0 < α`. -/
theorem vbpIterMatrix_eigenvalue_im_eq_zero_and_re_le_one {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ≤ 1 := by
  obtain ⟨u, hu, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  · obtain ⟨hxhat, hray⟩ := vbpIterMatrix_eigenvalue_eq_rayleigh hW hT hα γ hμ0 hu heig
    set xhat : EuclideanSpace ℂ I :=
      (‖WithLp.toLp 2 (u ∘ Sum.inl)‖)⁻¹ • WithLp.toLp 2 (u ∘ Sum.inl)
    rw [hray]
    exact ⟨Complex.ofReal_im _, (rayleigh_shift_ratio_lt_one hα
      (complexQuadForm_mul_inv_mul_nonneg hW hT xhat.ofLp)
      (complexQuadForm_pos_of_norm_eq_one hT hxhat)).le⟩

/-- Under the quadratic-form condition `(b - c) / 2 < α` on unit vectors, every complex eigenvalue
`μ` of `(vbpIterMatrix W T α γ).map Complex.ofReal` is real, lies strictly in `(-1, 1)`, and
satisfies `‖μ‖ < 1`. -/
theorem vbpIterMatrix_eigenvalue_norm_lt_one_of_cond {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ)
    (hcond : ∀ x : EuclideanSpace ℂ I, ‖x‖ = 1 →
      (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal)) :
    μ.im = 0 ∧ -1 < μ.re ∧ μ.re < 1 ∧ ‖μ‖ < 1 := by
  obtain ⟨u, hu, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  · obtain ⟨hxhat, hray⟩ := vbpIterMatrix_eigenvalue_eq_rayleigh hW hT hα γ hμ0 hu heig
    set xhat : EuclideanSpace ℂ I :=
      (‖WithLp.toLp 2 (u ∘ Sum.inl)‖)⁻¹ • WithLp.toLp 2 (u ∘ Sum.inl)
    have habs : |(α - complexQuadForm (W * T⁻¹ * W) xhat.ofLp) /
        (α + complexQuadForm T xhat.ofLp)| < 1 :=
      (abs_rayleigh_shift_ratio_lt_one_iff hα
        (complexQuadForm_mul_inv_mul_nonneg hW hT xhat.ofLp)
        (complexQuadForm_pos_of_norm_eq_one hT hxhat)).mpr (hcond xhat hxhat)
    rw [hray, Complex.ofReal_im, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨rfl, (abs_lt.mp habs).1, (abs_lt.mp habs).2, habs⟩

end EigenvalueRealnessAndBounds

/-! ### 3. Main convergence theorem, complex-system limit, and sharp equivalence -/

section ConvergenceAndSharpEquiv
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Main VBP convergence theorem**: when `W` is symmetric indefinite, `T` is symmetric positive
definite, `0 < α`, and `(x^* W T⁻¹ W x - x^* T x) / 2 < α` for every unit vector
`x : EuclideanSpace ℂ I`, the complexified VBP iteration matrix has spectral radius strictly less
than `1` and the stationary iteration `(vbpStep W T α γ g f)^[k] u₀` converges to the unique
solution `(cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f` for every right-hand side and initial guess. -/
theorem vbpIterMatrix_spectralRadius_lt_one_and_tendsto {W T : Matrix I I ℝ}
    (hW : IsSymmIndefinite W) (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ)
    (hcond : ∀ x : EuclideanSpace ℂ I, ‖x‖ = 1 →
      (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α) :
    spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1 ∧
      ∀ (g f : I → ℝ) (u₀ : I ⊕ I → ℝ),
        Tendsto (fun k : ℕ ↦ (vbpStep W T α γ g f)^[k] u₀) atTop
          (nhds ((cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f)) := by
  have hrho : spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1 :=
    spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one.mpr fun μ u hu heig ↦
      (vbpIterMatrix_eigenvalue_norm_lt_one_of_cond hW.isSymm hT hα γ hcond
        (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu, heig⟩)).2.2.2
  refine ⟨hrho, fun g f u₀ ↦ ?_⟩
  have hvbp : vbpStep W T α γ g f =
      splittingStep (vbpPrecond W T α γ) (vbpRemainder W T α γ) (Sum.elim g f) :=
    funext fun u ↦ vbpStep_def W T α γ g f u
  rw [hvbp]
  exact (forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_vbp hT hα.le) (isUnit_cslBlockMatrix hW.isSymm hT)).mpr
    (by rwa [← vbpIterMatrix_def]) (Sum.elim g f) u₀

/-- **Complex-system convergence corollary**: under the hypotheses of the VBP convergence theorem,
reconstructing `z_k = u_k - i v_k` from the `k`-th real VBP iterate `[u_k; -v_k]` yields a
sequence converging to `(cslComplexMatrix W T)⁻¹ *ᵥ (f + i g)` for every right-hand side and
initial guess. -/
theorem tendsto_vbpStep_complex_iterate {W T : Matrix I I ℝ}
    (hW : IsSymmIndefinite W) (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ)
    (hcond : ∀ x : EuclideanSpace ℂ I, ‖x‖ = 1 →
      (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α)
    (g f : I → ℝ) (u₀ : I ⊕ I → ℝ) :
    Tendsto
      (fun k : ℕ ↦ fun i : I ↦
        ((vbpStep W T α γ g f)^[k] u₀ (Sum.inl i) : ℂ) -
          Complex.I * ((vbpStep W T α γ g f)^[k] u₀ (Sum.inr i) : ℂ))
      atTop
      (nhds ((cslComplexMatrix W T)⁻¹ *ᵥ fun i : I ↦ (f i : ℂ) + Complex.I * (g i : ℂ))) := by
  have hconv := (vbpIterMatrix_spectralRadius_lt_one_and_tendsto hW hT hα γ hcond).2 g f u₀
  set uStar : I ⊕ I → ℝ := (cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f
  have hAu : cslBlockMatrix W T *ᵥ uStar = Sum.elim g f := by
    dsimp only [uStar]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((cslBlockMatrix W T).isUnit_iff_isUnit_det.mp
      (isUnit_cslBlockMatrix hW.isSymm hT)), one_mulVec]
  have huStar_elim : Sum.elim (uStar ∘ Sum.inl) (-(-(uStar ∘ Sum.inr))) = uStar := by
    ext (i | i) <;> simp
  rw [← huStar_elim, ← cslComplexMatrix_mulVec_eq_iff_cslBlockMatrix] at hAu
  have hzStar :
      (fun i : I ↦ (uStar (Sum.inl i) : ℂ) - Complex.I * (uStar (Sum.inr i) : ℂ)) =
        (cslComplexMatrix W T)⁻¹ *ᵥ fun i : I ↦ (f i : ℂ) + Complex.I * (g i : ℂ) := by
    have hmul := congr_arg ((cslComplexMatrix W T)⁻¹ *ᵥ ·) hAu
    rw [mulVec_mulVec, nonsing_inv_mul _ ((cslComplexMatrix W T).isUnit_iff_isUnit_det.mp
      (isUnit_cslComplexMatrix hW.isSymm hT)), one_mulVec] at hmul
    simpa [sub_eq_add_neg] using hmul
  rw [← hzStar, tendsto_pi_nhds]
  intro i
  exact ((Complex.continuous_ofReal.tendsto _).comp
      (((continuous_apply (Sum.inl i)).tendsto _).comp hconv)).sub
    (((Complex.continuous_ofReal.tendsto _).comp
      (((continuous_apply (Sum.inr i)).tendsto _).comp hconv)).const_mul Complex.I)

private lemma exists_real_vec_ge_of_not_cond {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) (α : ℝ)
    (hnot : ¬ ∀ x : EuclideanSpace ℂ I, ‖x‖ = 1 →
      (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α) :
    Nonempty I ∧ ∃ v : I → ℝ, v ≠ 0 ∧
      v ⬝ᵥ ((α • 1 - W * T⁻¹ * W) *ᵥ v) ≤ -(v ⬝ᵥ ((T + α • 1) *ᵥ v)) := by
  push Not at hnot
  obtain ⟨x, hx1, hge⟩ := hnot
  have hneI : Nonempty I := by
    by_contra hemp
    have : IsEmpty I := not_nonempty_iff.mp hemp
    have hx0 : x = 0 := Subsingleton.elim _ _
    simp [hx0] at hx1
  let u : I → ℝ := fun i ↦ (x.ofLp i).re
  let w : I → ℝ := fun i ↦ (x.ofLp i).im
  have hnorm_sum : u ⬝ᵥ u + w ⬝ᵥ w = 1 := by
    rw [← complexNormSq_eq_re_im_sum, complexNormSq_ofLp_eq_norm_sq, hx1, one_pow]
  rw [(isSymm_mul_inv_mul_of_isSymm hW hT).complexQuadForm_eq_re_im_sum x.ofLp,
    hT.isHermitian.isSymm.complexQuadForm_eq_re_im_sum x.ofLp] at hge
  have htotal : 2 * α * (u ⬝ᵥ u + w ⬝ᵥ w) ≤
      (u ⬝ᵥ ((W * T⁻¹ * W) *ᵥ u) - u ⬝ᵥ (T *ᵥ u)) +
        (w ⬝ᵥ ((W * T⁻¹ * W) *ᵥ w) - w ⬝ᵥ (T *ᵥ w)) := by
    rw [hnorm_sum, mul_one]; linarith
  have hstep : ∀ z : I → ℝ,
      2 * α * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((W * T⁻¹ * W) *ᵥ z) - z ⬝ᵥ (T *ᵥ z) →
      z ⬝ᵥ ((α • 1 - W * T⁻¹ * W) *ᵥ z) ≤ -(z ⬝ᵥ ((T + α • 1) *ᵥ z)) := fun z hz ↦ by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  refine ⟨hneI, ?_⟩
  by_cases hu0 : u = 0
  · refine ⟨w, fun hw0 ↦ by simp [hu0, hw0] at hnorm_sum, hstep w ?_⟩
    simpa only [hu0, dotProduct_zero, mulVec_zero, sub_zero, zero_add] using htotal
  · by_cases hw0 : w = 0
    · refine ⟨u, hu0, hstep u ?_⟩
      simpa only [hw0, dotProduct_zero, mulVec_zero, sub_zero, add_zero] using htotal
    · by_cases hu_ineq : 2 * α * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((W * T⁻¹ * W) *ᵥ u) - u ⬝ᵥ (T *ᵥ u)
      · exact ⟨u, hu0, hstep u hu_ineq⟩
      · exact ⟨w, hw0, hstep w (by linarith)⟩

omit [DecidableEq I] in
private lemma exists_neg_one_le_genEigenpair_of_quad_le [Nonempty I] {A P : Matrix I I ℝ}
    (hA : A.IsSymm) (hP : P.PosDef) {v : I → ℝ} (hv : v ≠ 0)
    (hquad : v ⬝ᵥ (A *ᵥ v) ≤ -(v ⬝ᵥ (P *ᵥ v))) :
    ∃ (μ₀ : ℝ) (w : I → ℝ), μ₀ ≤ -1 ∧ w ≠ 0 ∧ A *ᵥ w = μ₀ • (P *ᵥ w) := by
  classical
  let S : Matrix I I ℝ := CFC.sqrt P
  have hS_sq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hS_symm : S.IsSymm := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.isSymm
  have hS_unit : IsUnit S := isUnit_of_mul_isUnit_left (hS_sq.symm ▸ hP.isUnit)
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  have hSinv_symm : S⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hS_symm.eq]
  let M : Matrix I I ℝ := S⁻¹ * A * S⁻¹
  have hM_symm : M.IsSymm := by
    dsimp only [M]
    rw [IsSymm, transpose_mul, transpose_mul, hSinv_symm.eq, hA.eq, Matrix.mul_assoc]
  let z : I → ℝ := S *ᵥ v
  have hz_ne : z ≠ 0 := fun hz0 ↦
    hv ((mulVec_injective_iff_isUnit.mpr hS_unit) (by simpa [z] using hz0))
  have hSinv_z : S⁻¹ *ᵥ z = v := by
    dsimp only [z]; rw [mulVec_mulVec, nonsing_inv_mul S hS_det, one_mulVec]
  have hz_quad : z ⬝ᵥ (M *ᵥ z) ≤ -(z ⬝ᵥ z) := by
    have h1 : z ⬝ᵥ (M *ᵥ z) = v ⬝ᵥ (A *ᵥ v) := by
      dsimp only [M]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hSinv_z,
        hSinv_symm.dotProduct_mulVec_comm, dotProduct_comm, hSinv_z]
    have h2 : z ⬝ᵥ z = v ⬝ᵥ (P *ᵥ v) := by
      dsimp only [z]
      rw [hS_symm.dotProduct_mulVec_comm, dotProduct_comm, mulVec_mulVec, hS_sq, dotProduct_comm]
    linarith
  have hz_pos : 0 < z ⬝ᵥ z := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := z)).mpr hz_ne
  have hmin_le : hM_symm.minEigenvalue ≤ -1 := by
    have hlo := hM_symm.minEigenvalue_mul_dotProduct_le z
    have hmul : hM_symm.minEigenvalue * (z ⬝ᵥ z) ≤ (-1) * (z ⬝ᵥ z) := by linarith
    exact le_of_mul_le_mul_right hmul hz_pos
  obtain ⟨q, hq1, heig⟩ := hM_symm.exists_unit_eigenvector_minEigenvalue
  have hq_ne : q ≠ 0 := fun hq0 ↦ by simp [hq0] at hq1
  let w : I → ℝ := S⁻¹ *ᵥ q
  refine ⟨hM_symm.minEigenvalue, w, hmin_le, fun hw0 ↦ hq_ne ((mulVec_injective_iff_isUnit.mpr
    (isUnit_nonsing_inv_iff.mpr hS_unit)) (by simpa [w] using hw0)), ?_⟩
  have hSw : S *ᵥ w = q := by
    dsimp only [w]; rw [mulVec_mulVec, mul_nonsing_inv S hS_det, one_mulVec]
  calc
    A *ᵥ w = (S * S⁻¹) *ᵥ (A *ᵥ w) := by rw [mul_nonsing_inv S hS_det, one_mulVec]
    _ = S *ᵥ (M *ᵥ q) := by dsimp only [M, w]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = hM_symm.minEigenvalue • (P *ᵥ w) := by
        rw [heig, mulVec_smul, ← hSw, mulVec_mulVec, hS_sq]

/-- **Sharp spectral-radius equivalence**: for symmetric `W`, symmetric positive definite `T`,
`0 < α`, and any `γ : ℝ`, `spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1` if
and only if `(x^* W T⁻¹ W x - x^* T x) / 2 < α` for every unit vector `x : EuclideanSpace ℂ I`. -/
theorem vbpIterMatrix_spectralRadius_lt_one_iff {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1 ↔
      ∀ x : EuclideanSpace ℂ I, ‖x‖ = 1 →
        (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α := by
  refine ⟨fun hrho ↦ ?_, fun hcond ↦ ?_⟩
  · by_contra hnot
    obtain ⟨hneI, v, hv_ne, hquad⟩ := exists_real_vec_ge_of_not_cond hW hT α hnot
    obtain ⟨μ₀, w, hμ₀_le, hw_ne, heig⟩ := @exists_neg_one_le_genEigenpair_of_quad_le I _ hneI
      (α • 1 - W * T⁻¹ * W) (T + α • 1)
      ((isSymm_one.smul α).sub (isSymm_mul_inv_mul_of_isSymm hW hT))
      (posDef_add_smul_one hT hα.le) v hv_ne hquad
    let wC : I → ℂ := Complex.ofReal ∘ w
    let μC : ℂ := (μ₀ : ℂ)
    have hmap : ∀ B : Matrix I I ℝ, (B.map Complex.ofReal) *ᵥ wC = Complex.ofReal ∘ (B *ᵥ w) :=
      fun B ↦ by ext i; exact (Complex.ofRealHom.map_mulVec B w i).symm
    have hschurC : (α : ℂ) • wC - ((W * T⁻¹ * W).map Complex.ofReal) *ᵥ wC =
        μC • (((T + α • 1).map Complex.ofReal) *ᵥ wC) := by
      have h1 : (α : ℂ) • wC - ((W * T⁻¹ * W).map Complex.ofReal) *ᵥ wC =
          Complex.ofReal ∘ ((α • (1 : Matrix I I ℝ) - W * T⁻¹ * W) *ᵥ w) := by
        rw [hmap]; ext i; simp [wC, sub_mulVec, smul_mulVec, one_mulVec]
      have h2 : μC • (((T + α • 1).map Complex.ofReal) *ᵥ wC) =
          Complex.ofReal ∘ (μ₀ • ((T + α • 1) *ᵥ w)) := by
        rw [hmap]; ext i; simp [μC]
      rw [h1, h2, heig]
    let yC : I → ℂ := -((T⁻¹.map Complex.ofReal) *ᵥ ((W.map Complex.ofReal) *ᵥ wC))
    have huC_ne : (Sum.elim wC yC : I ⊕ I → ℂ) ≠ 0 := fun hu0 ↦
      hw_ne (funext fun i ↦ Complex.ofReal_eq_zero.mp (congr_fun hu0 (Sum.inl i)))
    have hlt := (spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one.mp hrho) μC
      (Sum.elim wC yC) huC_ne ((vbpIterMatrix_mulVec_eq_smul_iff_schur hT hα.le γ
        (Complex.ofReal_ne_zero.mpr (by linarith)) wC yC).mpr ⟨rfl, hschurC⟩)
    rw [Complex.norm_real, Real.norm_eq_abs] at hlt
    linarith [neg_le_abs μ₀]
  · exact spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one.mpr fun μ u hu heig ↦
      (vbpIterMatrix_eigenvalue_norm_lt_one_of_cond hW hT hα γ hcond
        (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu, heig⟩)).2.2.2

/-- Unique solvability of the `2 × 2` real block system `cslBlockMatrix W T *ᵥ u = b`: when `W` is
symmetric and `T` is symmetric positive definite, `(cslBlockMatrix W T)⁻¹ *ᵥ b` is the unique
solution. -/
theorem existsUnique_cslBlockMatrix_mulVec_eq {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) (b : I ⊕ I → ℝ) :
    ∃! u : I ⊕ I → ℝ, cslBlockMatrix W T *ᵥ u = b ∧
      u = (cslBlockMatrix W T)⁻¹ *ᵥ b := by
  have hdet : IsUnit (cslBlockMatrix W T).det :=
    (cslBlockMatrix W T).isUnit_iff_isUnit_det.mp (isUnit_cslBlockMatrix hW hT)
  refine ⟨(cslBlockMatrix W T)⁻¹ *ᵥ b, ⟨?_, rfl⟩, fun u ⟨hu, _⟩ ↦ ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · have hmul := congr_arg ((cslBlockMatrix W T)⁻¹ *ᵥ ·) hu
    rwa [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hmul

/-- Unique solvability of the complex symmetric linear system `cslComplexMatrix W T *ᵥ x = d`: when
`W` is symmetric and `T` is symmetric positive definite, `(cslComplexMatrix W T)⁻¹ *ᵥ d` is the
unique solution. -/
theorem existsUnique_cslComplexMatrix_mulVec_eq {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) (d : I → ℂ) :
    ∃! x : I → ℂ, cslComplexMatrix W T *ᵥ x = d ∧
      x = (cslComplexMatrix W T)⁻¹ *ᵥ d := by
  have hdet : IsUnit (cslComplexMatrix W T).det :=
    (cslComplexMatrix W T).isUnit_iff_isUnit_det.mp (isUnit_cslComplexMatrix hW hT)
  refine ⟨(cslComplexMatrix W T)⁻¹ *ᵥ d, ⟨?_, rfl⟩, fun x ⟨hx, _⟩ ↦ ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · have hmul := congr_arg ((cslComplexMatrix W T)⁻¹ *ᵥ ·) hx
    rwa [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hmul

/-- **Spectral-radius global convergence characterization**: for symmetric `W`, symmetric positive
definite `T`, `0 ≤ α`, and any `γ : ℝ`, the VBP stationary iteration converges to the unique
solution `(cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f` for all `g, f : I → ℝ` and `u₀ : I ⊕ I → ℝ` if
and only if `spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1`. -/
theorem vbpStep_forall_tendsto_iff_spectralRadius_lt_one {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) :
    (∀ (g f : I → ℝ) (u₀ : I ⊕ I → ℝ),
        Tendsto (fun k : ℕ ↦ (vbpStep W T α γ g f)^[k] u₀) atTop
          (nhds ((cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f))) ↔
      spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1 := by
  have hvbp : ∀ g f : I → ℝ, vbpStep W T α γ g f =
      splittingStep (vbpPrecond W T α γ) (vbpRemainder W T α γ) (Sum.elim g f) :=
    fun g f ↦ funext fun u ↦ vbpStep_def W T α γ g f u
  have hiff :
      (∀ (g f : I → ℝ) (u₀ : I ⊕ I → ℝ),
          Tendsto (fun k : ℕ ↦ (vbpStep W T α γ g f)^[k] u₀) atTop
            (nhds ((cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f))) ↔
        ∀ (b u₀ : I ⊕ I → ℝ),
          Tendsto
            (fun k : ℕ ↦ (splittingStep (vbpPrecond W T α γ) (vbpRemainder W T α γ) b)^[k] u₀)
            atTop (nhds ((cslBlockMatrix W T)⁻¹ *ᵥ b)) := by
    refine ⟨fun h b u₀ ↦ ?_, fun h g f u₀ ↦ by rw [hvbp]; exact h (Sum.elim g f) u₀⟩
    have h0 := h (b ∘ Sum.inl) (b ∘ Sum.inr) u₀
    rwa [hvbp, Sum.elim_comp_inl_inr] at h0
  rw [hiff, forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_vbp hT hα) (isUnit_cslBlockMatrix hW hT), ← vbpIterMatrix_def]

/-- **Sharp global convergence equivalence**: for symmetric `W`, symmetric positive definite `T`,
`0 < α`, and any `γ : ℝ`, the VBP iteration converges to `(cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f`
for all `g, f : I → ℝ` and `u₀ : I ⊕ I → ℝ` if and only if
`(x^* W T⁻¹ W x - x^* T x) / 2 < α` for every unit vector `x : EuclideanSpace ℂ I`. -/
theorem vbpStep_forall_tendsto_iff {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    (∀ (g f : I → ℝ) (u₀ : I ⊕ I → ℝ),
        Tendsto (fun k : ℕ ↦ (vbpStep W T α γ g f)^[k] u₀) atTop
          (nhds ((cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f))) ↔
      ∀ x : EuclideanSpace ℂ I, ‖x‖ = 1 →
        (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α := by
  rw [vbpStep_forall_tendsto_iff_spectralRadius_lt_one hW hT hα.le γ,
    vbpIterMatrix_spectralRadius_lt_one_iff hW hT hα γ]

end ConvergenceAndSharpEquiv

/-! ### 4. Extremal eigenvalue and singular-value sufficient criteria -/

section SufficientCriteria
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Eigenvalue sufficient condition: if `(λ_max(W T⁻¹ W) - λ_min(T)) / 2 < α`, then
`(x^* W T⁻¹ W x - x^* T x) / 2 < α` holds for every unit vector `x : EuclideanSpace ℂ I`. -/
theorem vbp_cond_of_maxEigenvalue_sub_minEigenvalue_lt {W T : Matrix I I ℝ}
    (hW : W.IsSymm) (hT : T.PosDef) {α : ℝ}
    (heig : ((isSymm_mul_inv_mul_of_isSymm hW hT).maxEigenvalue -
      hT.isHermitian.isSymm.minEigenvalue) / 2 < α)
    (x : EuclideanSpace ℂ I) (hx : ‖x‖ = 1) :
    (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α := by
  have hb :=
    complexQuadForm_le_maxEigenvalue_of_norm_eq_one (isSymm_mul_inv_mul_of_isSymm hW hT) hx
  have hc := minEigenvalue_le_complexQuadForm_of_norm_eq_one hT.isHermitian.isSymm hx
  linarith

/-- Convergence under the extremal eigenvalue bound `(λ_max(W T⁻¹ W) - λ_min(T)) / 2 < α`. -/
theorem vbpIterMatrix_spectralRadius_lt_one_of_eigenvalue_bound {W T : Matrix I I ℝ}
    (hW : IsSymmIndefinite W) (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ)
    (heig : ((isSymm_mul_inv_mul_of_isSymm hW.isSymm hT).maxEigenvalue -
      hT.isHermitian.isSymm.minEigenvalue) / 2 < α) :
    spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1 ∧
      ∀ (g f : I → ℝ) (u₀ : I ⊕ I → ℝ),
        Tendsto (fun k : ℕ ↦ (vbpStep W T α γ g f)^[k] u₀) atTop
          (nhds ((cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f)) :=
  vbpIterMatrix_spectralRadius_lt_one_and_tendsto hW hT hα γ
    (vbp_cond_of_maxEigenvalue_sub_minEigenvalue_lt hW.isSymm hT heig)

/-- Threshold parameter `β = (σ_max(W)² / λ_min(T) - λ_min(T)) / 2` for the singular-value
sufficient convergence criterion of the VBP iteration. -/
noncomputable def vbpSingularBeta (W : Matrix I I ℝ) {T : Matrix I I ℝ} (hT : T.PosDef) : ℝ :=
  (W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue -
    hT.isHermitian.isSymm.minEigenvalue) / 2

/-- Definitional expansion of `vbpSingularBeta`. -/
theorem vbpSingularBeta_def (W : Matrix I I ℝ) {T : Matrix I I ℝ} (hT : T.PosDef) :
    vbpSingularBeta W hT =
      (W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue -
        hT.isHermitian.isSymm.minEigenvalue) / 2 := by
  rfl

/-- Singular-value sufficient condition: on a nonempty index type, if
`max 0 (vbpSingularBeta W hT) < α`, then `0 < α` and `(x^* W T⁻¹ W x - x^* T x) / 2 < α` for
every unit vector `x : EuclideanSpace ℂ I`. -/
theorem vbp_cond_of_max_zero_vbpSingularBeta_lt [Nonempty I] {W T : Matrix I I ℝ}
    (hW : W.IsSymm) (hT : T.PosDef) {α : ℝ} (hβ : max 0 (vbpSingularBeta W hT) < α) :
    0 < α ∧
      ∀ x : EuclideanSpace ℂ I, ‖x‖ = 1 →
        (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α := by
  have hβ_lt : vbpSingularBeta W hT < α := lt_of_le_of_lt (le_max_right _ _) hβ
  refine ⟨lt_of_le_of_lt (le_max_left _ _) hβ, fun x hx ↦ ?_⟩
  have hb := complexQuadForm_le_sq_maxSingularValue_div_minEigenvalue_of_norm_eq_one hW hT hx
  have hc := minEigenvalue_le_complexQuadForm_of_norm_eq_one hT.isHermitian.isSymm hx
  rw [vbpSingularBeta_def] at hβ_lt
  linarith

/-- Convergence under the singular-value threshold bound `max 0 (vbpSingularBeta W hT) < α`. -/
theorem vbpIterMatrix_spectralRadius_lt_one_of_singular_bound {W T : Matrix I I ℝ}
    (hW : IsSymmIndefinite W) (hT : T.PosDef) {α : ℝ} (γ : ℝ)
    (hβ : max 0 (vbpSingularBeta W hT) < α) :
    spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) < 1 ∧
      ∀ (g f : I → ℝ) (u₀ : I ⊕ I → ℝ),
        Tendsto (fun k : ℕ ↦ (vbpStep W T α γ g f)^[k] u₀) atTop
          (nhds ((cslBlockMatrix W T)⁻¹ *ᵥ Sum.elim g f)) := by
  have hne : Nonempty I := hW.nonempty
  obtain ⟨hα, hcond⟩ := vbp_cond_of_max_zero_vbpSingularBeta_lt hW.isSymm hT hβ
  exact vbpIterMatrix_spectralRadius_lt_one_and_tendsto hW hT hα γ hcond

end SufficientCriteria

/-! ### 5. Invariance of characteristic polynomial, spectrum, and spectral radius in `γ` -/

section GammaInvariance
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma charpoly_map_ofReal (A : Matrix I I ℝ) :
    (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom :=
  Matrix.charpoly_map A Complex.ofRealHom

private lemma charpoly_vbpPrecond_inv_mul_aux (W : Matrix I I ℝ) {T : Matrix I I ℝ}
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) :
    ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).charpoly =
      (vbpTheta1 W T α).charpoly * (X - 1) ^ Fintype.card I := by
  rw [charpoly_mul_comm, cslBlockMatrix_mul_vbpPrecond_inv hT hα, charpoly_fromBlocks_zero₂₁,
    charpoly_one]

/-- The characteristic polynomial of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` is independent
of `γ`. -/
theorem charpoly_vbpPrecond_inv_mul_cslBlockMatrix_eq (W : Matrix I I ℝ) {T : Matrix I I ℝ}
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ₁ γ₂ : ℝ) :
    ((vbpPrecond W T α γ₁)⁻¹ * cslBlockMatrix W T).charpoly =
      ((vbpPrecond W T α γ₂)⁻¹ * cslBlockMatrix W T).charpoly := by
  rw [charpoly_vbpPrecond_inv_mul_aux W hT hα γ₁,
    charpoly_vbpPrecond_inv_mul_aux W hT hα γ₂]

/-- The real spectrum of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T` is independent of `γ`. -/
theorem spectrum_real_vbpPrecond_inv_mul_cslBlockMatrix_eq (W : Matrix I I ℝ) {T : Matrix I I ℝ}
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ₁ γ₂ : ℝ) :
    spectrum ℝ ((vbpPrecond W T α γ₁)⁻¹ * cslBlockMatrix W T) =
      spectrum ℝ ((vbpPrecond W T α γ₂)⁻¹ * cslBlockMatrix W T) := by
  ext μ
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    charpoly_vbpPrecond_inv_mul_cslBlockMatrix_eq W hT hα γ₁ γ₂]

/-- The complex spectrum of `((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal`
is independent of `γ`. -/
theorem spectrum_complex_vbpPrecond_inv_mul_cslBlockMatrix_eq (W : Matrix I I ℝ)
    {T : Matrix I I ℝ} (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ₁ γ₂ : ℝ) :
    spectrum ℂ (((vbpPrecond W T α γ₁)⁻¹ * cslBlockMatrix W T).map Complex.ofReal) =
      spectrum ℂ (((vbpPrecond W T α γ₂)⁻¹ * cslBlockMatrix W T).map Complex.ofReal) := by
  ext μ
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    charpoly_map_ofReal, charpoly_map_ofReal,
    charpoly_vbpPrecond_inv_mul_cslBlockMatrix_eq W hT hα γ₁ γ₂]

/-- The complex spectrum of `(vbpIterMatrix W T α γ).map Complex.ofReal` is independent of `γ`. -/
theorem spectrum_complex_vbpIterMatrix_eq (W : Matrix I I ℝ) {T : Matrix I I ℝ}
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ₁ γ₂ : ℝ) :
    spectrum ℂ ((vbpIterMatrix W T α γ₁).map Complex.ofReal) =
      spectrum ℂ ((vbpIterMatrix W T α γ₂).map Complex.ofReal) := by
  have hmem_iff : ∀ (γ : ℝ) (μ : ℂ),
      μ ∈ spectrum ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal) ↔
        1 - μ ∈
          spectrum ℂ (((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal) := by
    intro γ μ
    have hiter : (vbpIterMatrix W T α γ).map Complex.ofReal =
        1 - ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal := by
      have h1 : vbpIterMatrix W T α γ = 1 - (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T := by
        rw [← one_sub_vbpIterMatrix_of_posDef hT hα, sub_sub_cancel]
      rw [h1]; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hiter, mem_spectrum_iff_exists_mulVec_eq_smul, mem_spectrum_iff_exists_mulVec_eq_smul]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [sub_mulVec, one_mulVec, sub_smul, one_smul]
    exact ⟨fun h ↦ by simpa [sub_sub_cancel] using congr_arg (v - ·) h,
      fun h ↦ by simpa [sub_sub_cancel] using congr_arg (v - ·) h⟩
  ext μ
  rw [hmem_iff γ₁ μ, hmem_iff γ₂ μ,
    spectrum_complex_vbpPrecond_inv_mul_cslBlockMatrix_eq W hT hα γ₁ γ₂]

/-- The spectral radius `spectralRadius ℂ ((vbpIterMatrix W T α γ).map Complex.ofReal)` is
independent of `γ`. -/
theorem spectralRadius_vbpIterMatrix_eq (W : Matrix I I ℝ) {T : Matrix I I ℝ}
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ₁ γ₂ : ℝ) :
    spectralRadius ℂ ((vbpIterMatrix W T α γ₁).map Complex.ofReal) =
      spectralRadius ℂ ((vbpIterMatrix W T α γ₂).map Complex.ofReal) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    spectrum_complex_vbpIterMatrix_eq W hT hα γ₁ γ₂]

end GammaInvariance

end Papers.arxiv_2608_29985
