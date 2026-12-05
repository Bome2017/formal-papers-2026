module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
import PaperLib.Probability.Concentration.VectorBernstein
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Whitened Sample Covariance and Hilbert-Space Vector Bernstein Concentration Bridge

This module provides random-matrix and Hilbert-space concentration bounds supporting the
misspecified kernel ridge regression analysis in `arXiv:2605.05967v1`, proved under standard Lean
axioms from `PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic` and
`PaperLib.Probability.Concentration.VectorBernstein`:

1. **Finite-dimensional whitened sample covariance concentration**:
   - Deterministic Loewner inversion lemma `posDef_isUnit_l2OpNorm_inv_le_of_half_smul_one_le`:
     if `(1 / 2 : ℝ) • 1 ≤ A` for symmetric `A`, then `A.PosDef`, `IsUnit A`, and `‖A⁻¹‖ ≤ 2`.
   - Deterministic small effective-dimension regime `half_smul_one_le_of_effectiveDim_lt_half`.
   - Unified tail bound `measureReal_whitened_resolvent_norm_gt_le`: for `delta ∈ (0, 1)` and
     `n ≥ 64 * dEff * log (576 * dEff / delta)`, the failure event has probability `≤ delta / 3`.
2. **Infinite-dimensional `ℓ²(ℕ)` vector Bernstein concentration**:
   - Measurable feature embeddings `whitenedLpVec` (norm `≤ √dEff`) and `rkhsLpVec` (norm `≤ √κ`)
     into `lp (fun _ : ℕ ↦ ℝ) 2`.
   - Concentration bounds `measureReal_whitened_vector_bernstein` (`≤ delta / 3`),
     `measureReal_rkhs_vector_bernstein` (`≤ delta / 2`), and
     `measureReal_rkhs_vector_bernstein_of_hasSum` (`≤ delta / 2`).

## Main declarations

* `Papers.arxiv_2605_05967.whitenedVec`, `whitenedVec_def`, `whitenedVec_apply`,
  `whitenedDiag`, `whitenedDiag_def`, `whitenedDiag_apply`,
  `whitenedEmpCov`, `whitenedEmpCov_def`, `whitenedEmpCov_apply`,
  `isSymm_one_sub_whitenedDiag_add_whitenedEmpCov`,
  `posDef_isUnit_l2OpNorm_inv_le_of_half_smul_one_le`,
  `half_smul_one_le_of_effectiveDim_lt_half`, `measureReal_whitened_resolvent_norm_gt_le`,
  `whitenedLpVec`, `whitenedLpVec_def`, `whitenedLpVec_apply_of_memℓp`, `whitenedLpVec_apply`,
  `norm_whitenedLpVec_le`, `rkhsLpVec`, `rkhsLpVec_def`, `rkhsLpVec_apply_of_memℓp`,
  `rkhsLpVec_apply`, `rkhsLpVec_apply_of_hasSum`, `norm_rkhsLpVec_le`,
  `norm_rkhsLpVec_le_of_hasSum`, `measureReal_whitened_vector_bernstein`,
  `measureReal_rkhs_vector_bernstein`, `measureReal_rkhs_vector_bernstein_of_hasSum`.

## Source correspondence

* `main.tex`:
  - Whitened sample covariance concentration (`\label{thm:fundlebtwo}`, lines 695–700):
    `Papers.arxiv_2605_05967.measureReal_whitened_resolvent_norm_gt_le`.
  - Infinite-dimensional RKHS / whitened vector Bernstein concentration (`\label{thm:fundleb}`,
    lines 366, 654; `\label{thm:fundlebtwo}`, lines 674, 717):
    `Papers.arxiv_2605_05967.measureReal_whitened_vector_bernstein`,
    `Papers.arxiv_2605_05967.measureReal_rkhs_vector_bernstein`, and
    `Papers.arxiv_2605_05967.measureReal_rkhs_vector_bernstein_of_hasSum`.

## Formalization notes

* `\label{thm:fundleb}` and `\label{thm:fundlebtwo}` (`arXiv:2605.05967v1`, `main.tex`, lines 366,
  654, 674, 717): the remainder expression `o_n` writes `1 + \sqrt{\log(c/\delta)}` (with
  `c = 2, 3`) without the factor of `2` inside the square root. The Pinelis–Gross vector
  Bernstein inequality yields `1 + \sqrt{2 \log(c/\delta)}`, formalized in
  `Papers.arxiv_2605_05967.measureReal_whitened_vector_bernstein`,
  `Papers.arxiv_2605_05967.measureReal_rkhs_vector_bernstein`, and
  `Papers.arxiv_2605_05967.measureReal_rkhs_vector_bernstein_of_hasSum`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2605_05967

/-! ### 1. Finite-Dimensional Whitened Sample Covariance Concentration -/

/-- Finite-dimensional whitened feature map `x ↦ (√(μ i / (tau + μ i)) * φ i x)_{i < M}`. -/
def whitenedVec {X : Type*} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ) (M : ℕ) (x : X) :
    Fin M → ℝ := fun i ↦ Real.sqrt (μ i / (tau + μ i)) * φ i x

/-- Definitional unfolding of `whitenedVec`. -/
lemma whitenedVec_def {X : Type*} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ) (M : ℕ) (x : X) :
    whitenedVec μ tau φ M x = fun i : Fin M ↦ Real.sqrt (μ i / (tau + μ i)) * φ i x := rfl

@[simp, grind =]
lemma whitenedVec_apply {X : Type*} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ) (M : ℕ) (x : X)
    (i : Fin M) : whitenedVec μ tau φ M x i = Real.sqrt (μ i / (tau + μ i)) * φ i x := rfl

/-- Finite-dimensional whitened population diagonal `Matrix.diagonal (μ i / (tau + μ i))`. -/
def whitenedDiag (μ : ℕ → ℝ) (tau : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun i : Fin M ↦ μ i / (tau + μ i))

/-- Definitional unfolding of `whitenedDiag`. -/
lemma whitenedDiag_def (μ : ℕ → ℝ) (tau : ℝ) (M : ℕ) :
    whitenedDiag μ tau M = Matrix.diagonal (fun i : Fin M ↦ μ i / (tau + μ i)) := rfl

@[simp, grind =]
lemma whitenedDiag_apply (μ : ℕ → ℝ) (tau : ℝ) (M : ℕ) (i j : Fin M) :
    whitenedDiag μ tau M i j = if i = j then μ i / (tau + μ i) else 0 := by
  simp [whitenedDiag, Matrix.diagonal_apply]

/-- Finite-dimensional whitened empirical covariance matrix from `n` samples `xs`. -/
def whitenedEmpCov {Ω X : Type*} {n : ℕ} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ)
    (M : ℕ) (xs : Fin n → Ω → X) (ω : Ω) : Matrix (Fin M) (Fin M) ℝ :=
  (n : ℝ)⁻¹ • ∑ t : Fin n,
    Matrix.vecMulVec (whitenedVec μ tau φ M (xs t ω)) (whitenedVec μ tau φ M (xs t ω))

/-- Definitional unfolding of `whitenedEmpCov`. -/
lemma whitenedEmpCov_def {Ω X : Type*} {n : ℕ} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ)
    (M : ℕ) (xs : Fin n → Ω → X) (ω : Ω) :
    whitenedEmpCov μ tau φ M xs ω = (n : ℝ)⁻¹ • ∑ t : Fin n,
      Matrix.vecMulVec (whitenedVec μ tau φ M (xs t ω)) (whitenedVec μ tau φ M (xs t ω)) := rfl

@[simp, grind =]
lemma whitenedEmpCov_apply {Ω X : Type*} {n : ℕ} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ)
    (M : ℕ) (xs : Fin n → Ω → X) (ω : Ω) (i j : Fin M) :
    whitenedEmpCov μ tau φ M xs ω i j = (n : ℝ)⁻¹ * ∑ t : Fin n,
      whitenedVec μ tau φ M (xs t ω) i * whitenedVec μ tau φ M (xs t ω) j := by
  simp [whitenedEmpCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma posSemidef_vecMulVec_self {M : ℕ} (v : Fin M → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · have hmul : (Matrix.vecMulVec v v).mulVec x = fun i ↦ v i * ∑ j : Fin M, v j * x j := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, Finset.mul_sum]
    rw [hmul]; simp only [dotProduct, star_trivial]
    have hsq : ∑ i : Fin M, x i * (v i * ∑ j : Fin M, v j * x j) =
        (∑ i : Fin M, v i * x i) ^ 2 := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsq]; exact sq_nonneg _

private lemma posSemidef_whitenedEmpCov {Ω X : Type*} {n : ℕ} (μ : ℕ → ℝ) (tau : ℝ)
    (φ : ℕ → X → ℝ) (M : ℕ) (xs : Fin n → Ω → X) (ω : Ω) :
    (whitenedEmpCov μ tau φ M xs ω).PosSemidef := by
  rw [whitenedEmpCov_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (posSemidef_vecMulVec_self _).add ih

/-- The matrix `(1 - whitenedDiag μ tau M) + whitenedEmpCov μ tau φ M xs ω` is symmetric. -/
lemma isSymm_one_sub_whitenedDiag_add_whitenedEmpCov {Ω X : Type*} {n : ℕ}
    (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ) (M : ℕ) (xs : Fin n → Ω → X) (ω : Ω) :
    ((1 - whitenedDiag μ tau M) + whitenedEmpCov μ tau φ M xs ω).IsSymm :=
  (Matrix.isSymm_one.sub (Matrix.isSymm_diagonal _)).add
    (Matrix.isHermitian_iff_isSymm.mp (posSemidef_whitenedEmpCov μ tau φ M xs ω).isHermitian)

/-- Deterministic Loewner inversion lemma: if `(1 / 2 : ℝ) • 1 ≤ A` for a symmetric matrix `A`,
then `A` is positive definite, invertible (`IsUnit`), and `‖A⁻¹‖ ≤ 2` in `Matrix.Norms.L2Operator`.
-/
theorem posDef_isUnit_l2OpNorm_inv_le_of_half_smul_one_le {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA_symm : A.IsSymm) (hA_le : (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) ≤ A) :
    A.PosDef ∧ IsUnit A ∧ ‖A⁻¹‖ ≤ 2 := by
  have hA_herm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA_symm
  have hsub_psd : (A - (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef :=
    Matrix.le_iff.mp hA_le
  have hquad (x : Fin M → ℝ) : (1 / 2 : ℝ) * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ A.mulVec x := by
    have hq := hsub_psd.dotProduct_mulVec_nonneg x
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    exact hq
  have hA_posDef : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hA_herm fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hxx : (0 : ℝ) < star x ⬝ᵥ x := by
      simpa [dotProduct, star_trivial] using Finset.sum_pos'
        (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    linarith [hquad x]
  refine ⟨hA_posDef, hA_posDef.isUnit, ?_⟩
  rw [← hA_posDef.inv.posSemidef.lambdaMax_eq_norm]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    rw [hA_posDef.inv.isHermitian.lambdaMax_le_iff_le_smul_one, Matrix.le_iff,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul 2)).sub
      hA_posDef.inv.isHermitian, fun x ↦ ?_⟩
    set y : Fin M → ℝ := A⁻¹.mulVec x
    have hAy : A.mulVec y = x := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_posDef.det_pos.ne'), Matrix.one_mulVec]
    have hxy_eq : x ⬝ᵥ y = y ⬝ᵥ A.mulVec y := by
      calc x ⬝ᵥ y = A.mulVec y ⬝ᵥ y := by rw [hAy]
        _ = y ⬝ᵥ A.mulVec y := dotProduct_comm _ _
    have h_id : star x ⬝ᵥ ((2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) - A⁻¹).mulVec x =
        2 * (star (x - (1 / 2 : ℝ) • y) ⬝ᵥ (x - (1 / 2 : ℝ) • y)) +
          (star y ⬝ᵥ A.mulVec y - (1 / 2 : ℝ) * (star y ⬝ᵥ y)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul]
      simp only [sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, star_trivial,
        smul_eq_mul]
      rw [dotProduct_comm y x, hxy_eq]; ring
    rw [h_id]
    have h_nn : 0 ≤ star (x - (1 / 2 : ℝ) • y) ⬝ᵥ (x - (1 / 2 : ℝ) • y) := by
      simpa [dotProduct, star_trivial] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    exact add_nonneg (mul_nonneg (by norm_num) h_nn) (sub_nonneg.mpr (hquad y))

private lemma summable_whitenedWeight {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {tau : ℝ} (htau : 0 < tau) :
    Summable (fun i ↦ μ i / (tau + μ i)) :=
  Summable.of_nonneg_of_le (fun i ↦ div_nonneg (hμ_nn i) (by linarith [hμ_nn i]))
    (fun i ↦ div_le_div_of_nonneg_left (hμ_nn i) htau (by linarith [hμ_nn i]))
    (hμ_sum.div_const tau)

private lemma whitenedWeight_le_tsum {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {tau : ℝ} (htau : 0 < tau) (i : ℕ) :
    μ i / (tau + μ i) ≤ ∑' j, μ j / (tau + μ j) :=
  (summable_whitenedWeight hμ_nn hμ_sum htau).le_tsum i
    (fun j _ ↦ div_nonneg (hμ_nn j) (by linarith [hμ_nn j]))

/-- Small effective-dimension regime (`dEff < 1 / 2`): deterministically for all sample realizations
`ω` and all truncations `M`, `(1 / 2 : ℝ) • 1 ≤ (1 - whitenedDiag μ tau M) + whitenedEmpCov ...`.
-/
theorem half_smul_one_le_of_effectiveDim_lt_half {Ω X : Type*} {n : ℕ}
    {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : Summable μ)
    {tau : ℝ} (htau : 0 < tau) (φ : ℕ → X → ℝ) (M : ℕ) (xs : Fin n → Ω → X)
    (hdEff : ∑' i, μ i / (tau + μ i) < 1 / 2) (ω : Ω) :
    (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) ≤
      (1 - whitenedDiag μ tau M) + whitenedEmpCov μ tau φ M xs ω := by
  have hdiag : (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) ≤ 1 - whitenedDiag μ tau M := by
    rw [Matrix.le_iff]
    have heq : (1 - whitenedDiag μ tau M) - (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) =
        Matrix.diagonal (fun i : Fin M ↦ 1 - μ i / (tau + μ i) - 1 / 2) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hnn : ∀ i : Fin M, 0 ≤ 1 - μ i / (tau + μ i) - 1 / 2 := fun i ↦ by
      linarith [whitenedWeight_le_tsum hμ_nn hμ_sum htau i]
    rw [heq]; exact Matrix.PosSemidef.diagonal hnn
  have hcov : (0 : Matrix (Fin M) (Fin M) ℝ) ≤ whitenedEmpCov μ tau φ M xs ω :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_whitenedEmpCov μ tau φ M xs ω)
  simpa only [add_zero] using add_le_add hdiag hcov

private lemma sum_whitenedVec_sq_le {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {tau : ℝ} (htau : 0 < tau) {φ : ℕ → X → ℝ}
    (hφ_bdd : ∀ i x, |φ i x| ≤ 1) (M : ℕ) (x : X) :
    ∑ i : Fin M, whitenedVec μ tau φ M x i ^ 2 ≤ ∑' j, μ j / (tau + μ j) := by
  have hterm (i : Fin M) : whitenedVec μ tau φ M x i ^ 2 ≤ μ i / (tau + μ i) := by
    have hw_nn : 0 ≤ μ i / (tau + μ i) := div_nonneg (hμ_nn i) (by linarith [hμ_nn i])
    rw [whitenedVec_apply, mul_pow, Real.sq_sqrt hw_nn]
    exact mul_le_of_le_one_right hw_nn
      (by rw [← sq_abs]; nlinarith [abs_nonneg (φ i x), hφ_bdd i x])
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  have hsum_eq : ∑ i : Fin M, μ i / (tau + μ i) =
      ∑ j ∈ (Finset.univ : Finset (Fin M)).map Fin.valEmbedding, μ j / (tau + μ j) := by
    rw [Finset.sum_map]; rfl
  rw [hsum_eq]
  exact (summable_whitenedWeight hμ_nn hμ_sum htau).sum_le_tsum _
    (fun j _ ↦ div_nonneg (hμ_nn j) (by linarith [hμ_nn j]))

private lemma l2OpNorm_vecMulVec_whitenedVec_le {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {tau : ℝ} (htau : 0 < tau) {φ : ℕ → X → ℝ}
    (hφ_bdd : ∀ i x, |φ i x| ≤ 1) {M : ℕ} (hM : 0 < M) (x : X) :
    ‖Matrix.vecMulVec (whitenedVec μ tau φ M x) (whitenedVec μ tau φ M x)‖ ≤
      ∑' j, μ j / (tau + μ j) := by
  set dEff := ∑' j, μ j / (tau + μ j)
  set W := Matrix.vecMulVec (whitenedVec μ tau φ M x) (whitenedVec μ tau φ M x)
  have hW_psd : W.PosSemidef := posSemidef_vecMulVec_self _
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [← hW_psd.lambdaMax_eq_norm,
    (Matrix.isHermitian_iff_isSymm.mp hW_psd.isHermitian).lambdaMax_le_iff_le_smul_one,
    Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul dEff)).sub
    hW_psd.isHermitian, fun u ↦ ?_⟩
  have hW_mul : W.mulVec u = fun i ↦ whitenedVec μ tau φ M x i *
      ∑ j : Fin M, whitenedVec μ tau φ M x j * u j := by
    ext i; simp [W, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, Finset.mul_sum]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hW_mul]
  simp only [dotProduct, star_trivial, sub_nonneg]
  have hcs : ∑ i : Fin M, u i * (whitenedVec μ tau φ M x i *
      ∑ j : Fin M, whitenedVec μ tau φ M x j * u j) =
      (∑ i : Fin M, u i * whitenedVec μ tau φ M x i) ^ 2 := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcs]
  calc (∑ i : Fin M, u i * whitenedVec μ tau φ M x i) ^ 2
      ≤ (∑ i : Fin M, u i ^ 2) * ∑ i : Fin M, whitenedVec μ tau φ M x i ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (whitenedVec μ tau φ M x)
    _ ≤ (∑ i : Fin M, u i ^ 2) * dEff :=
        mul_le_mul_of_nonneg_left (sum_whitenedVec_sq_le hμ_nn hμ_sum htau hφ_bdd M x)
          (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i))
    _ = dEff * ∑ x, u x * u x := by simp only [sq, mul_comm]

private lemma measurable_whitenedMat {X : Type*} [MeasurableSpace X] (μ : ℕ → ℝ) (tau : ℝ)
    {φ : ℕ → X → ℝ} (hφ_meas : ∀ i, Measurable (φ i)) (M : ℕ) :
    Measurable (fun x : X ↦ Matrix.vecMulVec (whitenedVec μ tau φ M x)
      (whitenedVec μ tau φ M x)) := by
  change Measurable (fun x : X ↦ fun i j : Fin M ↦
    whitenedVec μ tau φ M x i * whitenedVec μ tau φ M x j)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  exact ((hφ_meas i).const_mul _).mul ((hφ_meas j).const_mul _)

private lemma integral_whitenedMat_eq {X : Type*} [MeasurableSpace X] {D : Measure X}
    [IsProbabilityMeasure D] {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : Summable μ)
    {tau : ℝ} (htau : 0 < tau) {φ : ℕ → X → ℝ} (hφ_meas : ∀ i, Measurable (φ i))
    (hφ_ortho : ∀ i j, ∫ x, φ i x * φ j x ∂D = if i = j then 1 else 0)
    (hφ_bdd : ∀ i x, |φ i x| ≤ 1) (M : ℕ) :
    ∫ x, Matrix.vecMulVec (whitenedVec μ tau φ M x) (whitenedVec μ tau φ M x) ∂D =
      whitenedDiag μ tau M := by
  ext i j; have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le i.1) i.2
  let W : X → Matrix (Fin M) (Fin M) ℝ :=
    fun x ↦ Matrix.vecMulVec (whitenedVec μ tau φ M x) (whitenedVec μ tau φ M x)
  have hW_int : Integrable W D :=
    Integrable.of_bound (measurable_whitenedMat μ tau hφ_meas M).aestronglyMeasurable
      (∑' k, μ k / (tau + μ k))
      (Eventually.of_forall fun x ↦ l2OpNorm_vecMulVec_whitenedVec_le hμ_nn hμ_sum htau hφ_bdd hM x)
  let evalCLM : Matrix (Fin M) (Fin M) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomm : ∫ x, W x i j ∂D = (∫ x, W x ∂D) i j := evalCLM.integral_comp_comm hW_int
  rw [← hcomm]
  have h_entry : (fun x ↦ W x i j) = fun x ↦
      (Real.sqrt (μ i / (tau + μ i)) * Real.sqrt (μ j / (tau + μ j))) * (φ i x * φ j x) := by
    ext x; simp only [W, Matrix.vecMulVec_apply, whitenedVec_apply]; ring
  rw [h_entry, integral_const_mul, hφ_ortho i j, whitenedDiag_apply]
  simp only [Fin.val_inj]; split_ifs with hij
  · subst hij; rw [Real.mul_self_sqrt (div_nonneg (hμ_nn i) (by linarith [hμ_nn i])), mul_one]
  · simp

private lemma measurable_mat_sq (M : ℕ) :
    Measurable (fun A : Matrix (Fin M) (Fin M) ℝ ↦ A ^ 2) := by
  simp_rw [sq]
  change Measurable
    (fun A : Matrix (Fin M) (Fin M) ℝ ↦ fun i j : Fin M ↦ ∑ k : Fin M, A i k * A k j)
  have h_entry : ∀ r c : Fin M, Measurable (fun A : Matrix (Fin M) (Fin M) ℝ ↦ A r c) :=
    fun r ↦ measurable_pi_iff.mp (measurable_pi_iff.mp measurable_id r)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (h_entry i k).mul (h_entry k j)

private lemma integral_whitenedMat_sq_le {X : Type*} [MeasurableSpace X] {D : Measure X}
    [IsProbabilityMeasure D] {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : Summable μ)
    {tau : ℝ} (htau : 0 < tau) {φ : ℕ → X → ℝ} (hφ_meas : ∀ i, Measurable (φ i))
    (hφ_ortho : ∀ i j, ∫ x, φ i x * φ j x ∂D = if i = j then 1 else 0)
    (hφ_bdd : ∀ i x, |φ i x| ≤ 1) {M : ℕ} (hM : 0 < M) :
    ∫ x, (whitenedDiag μ tau M -
      Matrix.vecMulVec (whitenedVec μ tau φ M x) (whitenedVec μ tau φ M x)) ^ 2 ∂D ≤
      (∑' j, μ j / (tau + μ j)) • whitenedDiag μ tau M := by
  set dEff := ∑' j, μ j / (tau + μ j); set D_M := whitenedDiag μ tau M
  let W : X → Matrix (Fin M) (Fin M) ℝ :=
    fun x ↦ Matrix.vecMulVec (whitenedVec μ tau φ M x) (whitenedVec μ tau φ M x)
  have hW_int : Integrable W D :=
    Integrable.of_bound (measurable_whitenedMat μ tau hφ_meas M).aestronglyMeasurable dEff
      (Eventually.of_forall fun x ↦ l2OpNorm_vecMulVec_whitenedVec_le hμ_nn hμ_sum htau hφ_bdd hM x)
  have hW_mean : ∫ x, W x ∂D = D_M :=
    integral_whitenedMat_eq hμ_nn hμ_sum htau hφ_meas hφ_ortho hφ_bdd M
  have hW_sq_pt (x : X) : W x ^ 2 = (∑ k : Fin M, whitenedVec μ tau φ M x k ^ 2) • W x := by
    ext i j; simp only [W, sq, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hW_sq_int : Integrable (fun x ↦ W x ^ 2) D :=
    Integrable.of_bound
      ((measurable_mat_sq M).comp (measurable_whitenedMat μ tau hφ_meas M)).aestronglyMeasurable
      (dEff ^ 2) (Eventually.of_forall fun x ↦ by
        rw [sq]
        have hn := l2OpNorm_vecMulVec_whitenedVec_le hμ_nn hμ_sum htau hφ_bdd hM x
        have hd : 0 ≤ dEff := tsum_nonneg fun i ↦ div_nonneg (hμ_nn i) (by linarith [hμ_nn i])
        simpa [sq] using (norm_mul_le (W x) (W x)).trans (mul_le_mul hn hn (norm_nonneg _) hd))
  have h_exp : (fun x ↦ (D_M - W x) ^ 2) =
      fun x ↦ D_M ^ 2 - D_M * W x - W x * D_M + W x ^ 2 := by
    ext x i j
    simp only [sq, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]; ring
  have h_int_eq : ∫ x, (D_M - W x) ^ 2 ∂D = (∫ x, W x ^ 2 ∂D) - D_M ^ 2 := by
    rw [h_exp]
    have h1 : Integrable (fun x ↦ D_M ^ 2 - D_M * W x) D :=
      (integrable_const _).sub (hW_int.const_mul D_M)
    have h2 : Integrable (fun x ↦ D_M ^ 2 - D_M * W x - W x * D_M) D :=
      h1.sub (hW_int.mul_const D_M)
    have h_left : ∫ x, D_M * W x ∂D = D_M * ∫ x, W x ∂D :=
      (ContinuousLinearMap.mul ℝ (Matrix (Fin M) (Fin M) ℝ) D_M).integral_comp_comm hW_int
    have h_right : ∫ x, W x * D_M ∂D = (∫ x, W x ∂D) * D_M :=
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin M) (Fin M) ℝ)).flip D_M).integral_comp_comm hW_int
    rw [integral_add h2 hW_sq_int, integral_sub h1 (hW_int.mul_const D_M),
      integral_sub (integrable_const _) (hW_int.const_mul D_M), integral_const,
      h_left, h_right, hW_mean, probReal_univ, one_smul]
    simp only [sq]; abel
  rw [h_int_eq, Matrix.le_iff]
  have h_symm_int : (∫ x, W x ^ 2 ∂D).IsSymm := by
    rw [Matrix.IsSymm.ext_iff]; intro i j
    let evalCLM : Matrix (Fin M) (Fin M) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A j i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let evalCLM' : Matrix (Fin M) (Fin M) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change evalCLM (∫ x, W x ^ 2 ∂D) = evalCLM' (∫ x, W x ^ 2 ∂D)
    rw [← evalCLM.integral_comp_comm hW_sq_int, ← evalCLM'.integral_comp_comm hW_sq_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ Matrix.IsSymm.ext_iff.mp
      (Matrix.isHermitian_iff_isSymm.mp ((posSemidef_vecMulVec_self _).pow 2).isHermitian) i j)
  have h_symm : (dEff • D_M - ((∫ x, W x ^ 2 ∂D) - D_M ^ 2)).IsSymm :=
    ((Matrix.isSymm_diagonal _).smul dEff).sub (h_symm_int.sub ((Matrix.isSymm_diagonal _).pow 2))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr h_symm, fun u ↦ ?_⟩
  let q : Matrix (Fin M) (Fin M) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A : Matrix (Fin M) (Fin M) ℝ ↦ dotProduct u (Matrix.mulVec A u)
      map_add' := fun A B ↦ by simp only [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp only [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  have hq_sq : ∫ x, q (W x ^ 2) ∂D = q (∫ x, W x ^ 2 ∂D) := q.integral_comp_comm hW_sq_int
  have hq_W : ∫ x, q (W x) ∂D = q (∫ x, W x ∂D) := q.integral_comp_comm hW_int
  have h_pt_le (x : X) : q (W x ^ 2) ≤ dEff * q (W x) := by
    change dotProduct u (Matrix.mulVec (W x ^ 2) u) ≤ dEff * dotProduct u (Matrix.mulVec (W x) u)
    rw [hW_sq_pt x, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h_nn : 0 ≤ dotProduct u (Matrix.mulVec (W x) u) := by
      simpa using (posSemidef_vecMulVec_self (whitenedVec μ tau φ M x)).dotProduct_mulVec_nonneg u
    exact mul_le_mul_of_nonneg_right (sum_whitenedVec_sq_le hμ_nn hμ_sum htau hφ_bdd M x) h_nn
  have h_int_le : q (∫ x, W x ^ 2 ∂D) ≤ dEff * q D_M := by
    rw [← hq_sq, ← hW_mean, ← hq_W, ← integral_const_mul]
    exact integral_mono (q.integrable_comp hW_sq_int) ((q.integrable_comp hW_int).const_mul dEff)
      h_pt_le
  have h_DM_sq : 0 ≤ q (D_M ^ 2) :=
    ((Matrix.PosSemidef.diagonal fun i : Fin M ↦
      div_nonneg (hμ_nn i) (by linarith [hμ_nn i])).pow 2).dotProduct_mulVec_nonneg u
  have hq_eval : star u ⬝ᵥ (dEff • D_M - ((∫ x, W x ^ 2 ∂D) - D_M ^ 2)).mulVec u =
      dEff * q D_M - (q (∫ x, W x ^ 2 ∂D) - q (D_M ^ 2)) := by
    change dotProduct u (Matrix.mulVec (dEff • D_M - ((∫ x, W x ^ 2 ∂D) - D_M ^ 2)) u) = _
    simp only [q, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hq_eval]; linarith

private lemma l2OpNorm_whitenedDiag_le {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    {tau : ℝ} (htau : 0 < tau) (M : ℕ) :
    ‖whitenedDiag μ tau M‖ ≤ 1 := by
  rw [whitenedDiag_def, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (div_nonneg (hμ_nn i) (by linarith [hμ_nn i]))]
  exact ((div_lt_one (by linarith [hμ_nn i])).mpr (by linarith)).le

private lemma exp_resolvent_tail_le {M : ℕ} {dEff delta : ℝ} {n : ℕ}
    (hdEff : 1 / 2 ≤ dEff) (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1)
    (hn_sample : (n : ℝ) ≥ 64 * dEff * Real.log (576 * dEff / delta))
    {V : Matrix (Fin M) (Fin M) ℝ} (hV_norm : ‖V‖ = dEff / (n : ℝ))
    (hV_dim : V.intrinsicDim ≤ 1 + dEff) :
    2 * V.intrinsicDim * Real.exp
      (-((1 / 2 : ℝ) ^ 2 / 2) / (‖V‖ + ((1 + dEff) / (n : ℝ)) * (1 / 2) / 3)) ≤ delta / 3 := by
  have hdEff_pos : 0 < dEff := by linarith
  have hlog_pos : 0 < Real.log (576 * dEff / delta) := by
    apply Real.log_pos; rw [one_lt_div hdelta.1]; nlinarith [hdelta.2]
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < 64 * dEff * Real.log (576 * dEff / delta) := by positivity
    linarith
  set L := Real.log (576 * dEff / delta)
  have hdenom_le : ‖V‖ + ((1 + dEff) / (n : ℝ)) * (1 / 2) / 3 ≤ (3 / 2 : ℝ) * dEff / (n : ℝ) := by
    have h_eq : dEff / (n : ℝ) + ((1 + dEff) / (n : ℝ)) * (1 / 2) / 3 =
        (7 * dEff + 1) / (6 * (n : ℝ)) := by ring
    rw [hV_norm, h_eq, div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
  have h_exp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (‖V‖ + ((1 + dEff) / (n : ℝ)) * (1 / 2) / 3)) ≤
      delta / (576 * dEff) := by
    have h1 : L ≤ ((1 / 2 : ℝ) ^ 2 / 2) / (‖V‖ + ((1 + dEff) / (n : ℝ)) * (1 / 2) / 3) := by
      rw [le_div_iff₀ (by rw [hV_norm]; positivity), mul_comm]
      calc (‖V‖ + ((1 + dEff) / (n : ℝ)) * (1 / 2) / 3) * L
          ≤ ((3 / 2 : ℝ) * dEff / (n : ℝ)) * L := mul_le_mul_of_nonneg_right hdenom_le hlog_pos.le
        _ = (3 / 2 : ℝ) * (dEff * L) / (n : ℝ) := by ring
        _ ≤ (3 / 2 : ℝ) * ((n : ℝ) / 64) / (n : ℝ) := by gcongr; linarith
        _ = 3 / 128 := by field_simp; ring
        _ ≤ (1 / 2 : ℝ) ^ 2 / 2 := by norm_num
    have h2 : -((1 / 2 : ℝ) ^ 2 / 2) / (‖V‖ + ((1 + dEff) / (n : ℝ)) * (1 / 2) / 3) ≤ -L := by
      rw [neg_div]; exact neg_le_neg h1
    refine (Real.exp_le_exp.mpr h2).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (by norm_num) hdEff_pos) hdelta.1), inv_div]
  have hdim_le : 2 * V.intrinsicDim ≤ 6 * dEff := by linarith
  calc 2 * V.intrinsicDim * Real.exp
        (-((1 / 2 : ℝ) ^ 2 / 2) / (‖V‖ + ((1 + dEff) / (n : ℝ)) * (1 / 2) / 3))
      ≤ (6 * dEff) * (delta / (576 * dEff)) :=
        mul_le_mul hdim_le h_exp_le (Real.exp_pos _).le (by positivity)
    _ = delta / 96 := by field_simp; ring
    _ ≤ delta / 3 := by linarith [hdelta.1]

/-- **Whitened Sample Covariance Concentration**: for `n ≥ 1` i.i.d. samples `xs` from `D`,
orthonormal eigenfunctions `φ` bounded by `1`, summable nonnegative eigenvalues `μ`, and `tau > 0`,
if `delta ∈ (0, 1)` and `n ≥ 64 * dEff * log (576 * dEff / delta)` where
`dEff = ∑' i, μ i / (tau + μ i)`, then for every truncation `M : ℕ`,
`P.real {ω | ¬ (1 / 2 : ℝ) • 1 ≤ (1 - whitenedDiag μ tau M) + whitenedEmpCov ...} ≤ delta / 3`.
-/
theorem measureReal_whitened_resolvent_norm_gt_le {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure X} [IsProbabilityMeasure D] {n : ℕ} {xs : Fin n → Ω → X}
    (hxs_ind : iIndepFun xs P) (hxs_meas : ∀ t, Measurable (xs t))
    (hxs_law : ∀ t, Measure.map (xs t) P = D) {φ : ℕ → X → ℝ} (hφ_meas : ∀ i, Measurable (φ i))
    (hφ_ortho : ∀ i j, ∫ x, φ i x * φ j x ∂D = if i = j then 1 else 0)
    (hφ_bdd : ∀ i x, |φ i x| ≤ 1) {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : Summable μ)
    {tau : ℝ} (htau : 0 < tau) {delta : ℝ} (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) (hn_one : 1 ≤ n)
    (hn_sample : (n : ℝ) ≥ 64 * (∑' i, μ i / (tau + μ i)) *
      Real.log (576 * (∑' i, μ i / (tau + μ i)) / delta)) (M : ℕ) :
    P.real {ω | ¬ (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) ≤
      (1 - whitenedDiag μ tau M) + whitenedEmpCov μ tau φ M xs ω} ≤ delta / 3 := by
  set dEff := ∑' i, μ i / (tau + μ i)
  rcases lt_or_ge dEff (1 / 2) with hdEff_lt | hdEff_ge
  · have hpt := half_smul_one_le_of_effectiveDim_lt_half hμ_nn hμ_sum htau φ M xs hdEff_lt
    have hemp : {ω | ¬ (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) ≤
        (1 - whitenedDiag μ tau M) + whitenedEmpCov μ tau φ M xs ω} = ∅ := by
      ext ω; exact iff_false_intro (not_not.mpr (hpt ω))
    rw [hemp, measureReal_empty]; linarith [hdelta.1]
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · have hsub0 : ∀ A : Matrix (Fin 0) (Fin 0) ℝ,
          (1 / 2 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ) ≤ A := fun A ↦ by
        rw [Subsingleton.elim A ((1 / 2 : ℝ) • 1)]
      have hemp : {ω | ¬ (1 / 2 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ) ≤
          (1 - whitenedDiag μ tau 0) + whitenedEmpCov μ tau φ 0 xs ω} = ∅ := by
        ext ω; exact iff_false_intro (not_not.mpr (hsub0 _))
      rw [hemp, measureReal_empty]; linarith [hdelta.1]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_one
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      set D_M := whitenedDiag μ tau M
      let W : X → Matrix (Fin M) (Fin M) ℝ :=
        fun x ↦ Matrix.vecMulVec (whitenedVec μ tau φ M x) (whitenedVec μ tau φ M x)
      let Z : Fin n → Ω → Matrix (Fin M) (Fin M) ℝ :=
        fun t ω ↦ (n : ℝ)⁻¹ • (D_M - W (xs t ω))
      have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
        ((measurable_whitenedMat μ tau hφ_meas M).comp (hxs_meas t)).const_sub D_M |>.const_smul
          (n : ℝ)⁻¹
      have hZ_ind : iIndepFun Z P := hxs_ind.comp (fun _ x ↦ (n : ℝ)⁻¹ • (D_M - W x))
        (fun _ ↦ ((measurable_whitenedMat μ tau hφ_meas M).const_sub D_M).const_smul (n : ℝ)⁻¹)
      have hZ_symm : ∀ t ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, (Z t ω).IsSymm :=
        fun t _ ↦ Eventually.of_forall fun ω ↦ ((Matrix.isSymm_diagonal _).sub
          (Matrix.isHermitian_iff_isSymm.mp (posSemidef_vecMulVec_self _).isHermitian)).smul _
      have hZ_mean : ∀ t ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Z t ω ∂P = 0 := fun t _ ↦ by
        have h_map : ∫ ω, W (xs t ω) ∂P = ∫ x, W x ∂D := by
          rw [← hxs_law t]; exact (integral_map (hxs_meas t).aemeasurable
            (measurable_whitenedMat μ tau hφ_meas M).aestronglyMeasurable).symm
        have h_int_W : Integrable (fun ω ↦ W (xs t ω)) P := Integrable.of_bound
          ((measurable_whitenedMat μ tau hφ_meas M).comp (hxs_meas t)).aestronglyMeasurable dEff
          (Eventually.of_forall fun ω ↦
            l2OpNorm_vecMulVec_whitenedVec_le hμ_nn hμ_sum htau hφ_bdd hM (xs t ω))
        rw [integral_smul, integral_sub (integrable_const D_M) h_int_W, integral_const,
          probReal_univ, one_smul, h_map,
          integral_whitenedMat_eq hμ_nn hμ_sum htau hφ_meas hφ_ortho hφ_bdd M, sub_self, smul_zero]
      set b : ℝ := (1 + dEff) / (n : ℝ); have hb : 0 ≤ b := by positivity
      have hZ_bdd : ∀ t ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, ‖Z t ω‖ ≤ b := fun t _ ↦
        Eventually.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right ((norm_sub_le D_M (W (xs t ω))).trans
            (add_le_add (l2OpNorm_whitenedDiag_le hμ_nn htau M)
              (l2OpNorm_vecMulVec_whitenedVec_le hμ_nn hμ_sum htau hφ_bdd hM (xs t ω))))
            (Nat.cast_nonneg n)
      let i0 : Fin M := ⟨0, hM⟩
      set V : Matrix (Fin M) (Fin M) ℝ :=
        (dEff / (n : ℝ)) • Matrix.diagonal (fun i : Fin M ↦ if i = i0 then 1 else μ i / (tau + μ i))
      have hV_psd : V.PosSemidef := by
        have hV_diag_nn : ∀ i : Fin M, 0 ≤ (if i = i0 then (1 : ℝ) else μ i / (tau + μ i)) :=
          fun i ↦ if h : i = i0 then by simp [h]
          else by simp only [h, ↓reduceIte]; exact div_nonneg (hμ_nn i) (by linarith [hμ_nn i])
        exact Matrix.PosSemidef.smul (Matrix.PosSemidef.diagonal hV_diag_nn) (by positivity)
      have hV_le : ∑ t ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Z t ω ^ 2 ∂P ≤ V := by
        have h_each (t : Fin n) : ∫ ω, Z t ω ^ 2 ∂P ≤ (dEff / (n : ℝ) ^ 2) • D_M := by
          have h_sq_eq : (fun ω ↦ Z t ω ^ 2) =
              fun ω ↦ ((n : ℝ) ^ 2)⁻¹ • (D_M - W (xs t ω)) ^ 2 := by
            ext ω; simp only [Z, smul_pow, inv_pow]
          have h_map_sq : ∫ ω, (D_M - W (xs t ω)) ^ 2 ∂P = ∫ x, (D_M - W x) ^ 2 ∂D := by
            rw [← hxs_law t]; exact (integral_map (hxs_meas t).aemeasurable
              ((measurable_mat_sq M).comp (measurable_const.sub
                (measurable_whitenedMat μ tau hφ_meas M))).aestronglyMeasurable).symm
          rw [h_sq_eq, integral_smul, h_map_sq, show dEff / (n : ℝ) ^ 2 = ((n : ℝ) ^ 2)⁻¹ * dEff by
            ring, ← smul_smul, Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp
            (integral_whitenedMat_sq_le hμ_nn hμ_sum htau hφ_meas hφ_ortho hφ_bdd hM)).smul
            (by positivity)
        refine (Finset.sum_le_sum fun t _ ↦ h_each t).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, show (n : ℝ) * (dEff / (n : ℝ) ^ 2) = dEff / (n : ℝ) by field_simp,
          Matrix.le_iff, ← smul_sub]
        refine Matrix.PosSemidef.smul ?_ (by positivity)
        have h_diff : Matrix.diagonal (fun i : Fin M ↦ if i = i0 then 1 else μ i / (tau + μ i)) -
            D_M = Matrix.diagonal (fun i : Fin M ↦
              (if i = i0 then 1 else μ i / (tau + μ i)) - μ i / (tau + μ i)) := by
          ext i j; by_cases hij : i = j <;> simp [D_M, hij]
        have h_diag_nn : ∀ i : Fin M,
            0 ≤ (if i = i0 then (1 : ℝ) else μ i / (tau + μ i)) - μ i / (tau + μ i) := by
          intro i; split_ifs
          · exact sub_nonneg.mpr ((div_lt_one (by linarith [hμ_nn i])).mpr (by linarith)).le
          · rw [sub_self]
        rw [h_diff]; exact Matrix.PosSemidef.diagonal h_diag_nn
      have hV_norm : ‖V‖ = dEff / (n : ℝ) := by
        have h_eq : V = Matrix.diagonal (fun i : Fin M ↦
            (dEff / (n : ℝ)) * (if i = i0 then 1 else μ i / (tau + μ i))) := by
          ext i j; by_cases hij : i = j <;> simp [V, hij]
        rw [h_eq, Matrix.l2_opNorm_diagonal]
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
        · have hi_nn : 0 ≤ (dEff / (n : ℝ)) * (if i = i0 then 1 else μ i / (tau + μ i)) := by
            split_ifs; · positivity
            · exact mul_nonneg (by positivity) (div_nonneg (hμ_nn i) (by linarith [hμ_nn i]))
          rw [Real.norm_of_nonneg hi_nn]; refine mul_le_of_le_one_right (by positivity) ?_
          split_ifs; · exact le_rfl
          · exact ((div_lt_one (by linarith [hμ_nn i])).mpr (by linarith)).le
        · have h_at_0 := norm_le_pi_norm (fun i : Fin M ↦
            (dEff / (n : ℝ)) * (if i = i0 then 1 else μ i / (tau + μ i))) i0
          simpa [Real.norm_of_nonneg (by positivity : 0 ≤ dEff / (n : ℝ))] using h_at_0
      have hV_dim : V.intrinsicDim ≤ 1 + dEff := by
        rw [Matrix.intrinsicDim_def, hV_norm]
        have htr : V.trace ≤ (dEff / (n : ℝ)) * (1 + dEff) := by
          have h_eq : V.trace = (dEff / (n : ℝ)) *
              ∑ i : Fin M, (if i = i0 then (1 : ℝ) else μ i / (tau + μ i)) := by
            simp [V, Matrix.trace, Finset.mul_sum]
          rw [h_eq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h_split : ∑ i : Fin M, (if i = i0 then (1 : ℝ) else μ i / (tau + μ i)) ≤
              1 + ∑ i : Fin M, μ i / (tau + μ i) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
            simp only [↓reduceIte, add_le_add_iff_left]
            exact (Finset.sum_congr rfl fun i hi ↦
              ite_eq_right (Finset.mem_erase.mp hi).1).trans_le
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i0 Finset.univ)
                fun i _ _ ↦ div_nonneg (hμ_nn i) (by linarith [hμ_nn i]))
          have hsum_eq : ∑ i : Fin M, μ i / (tau + μ i) =
              ∑ j ∈ (Finset.univ : Finset (Fin M)).map Fin.valEmbedding, μ j / (tau + μ j) := by
            rw [Finset.sum_map]; rfl
          have h_le_dEff : ∑ i : Fin M, μ i / (tau + μ i) ≤ dEff := hsum_eq ▸
            (summable_whitenedWeight hμ_nn hμ_sum htau).sum_le_tsum _
              (fun j _ ↦ div_nonneg (hμ_nn j) (by linarith [hμ_nn j]))
          linarith
        rw [div_le_iff₀ (by positivity : 0 < dEff / (n : ℝ))]; linarith
      have h_bern := Matrix.intrinsic_matrix_bernstein_lambdaMax hZ_ind
        (fun t ↦ (hZ_meas t).aemeasurable) hb hZ_symm hZ_mean hZ_bdd hV_psd hV_le
        (s := 1 / 2) (by norm_num) (Or.inl (by norm_num))
      have h_sub : {ω | ¬ (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) ≤
          (1 - D_M) + whitenedEmpCov μ tau φ M xs ω} ⊆
          {ω | (1 / 2 : ℝ) ≤ (∑ t : Fin n, Z t ω).lambdaMax} := by
        intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
        have hsum_eq : ∑ t : Fin n, Z t ω = D_M - whitenedEmpCov μ tau φ M xs ω := by
          simp only [Z, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
            inv_mul_cancel₀ hn_ne, one_smul, whitenedEmpCov_def, W]
        have hle_iff : (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) ≤
            (1 - D_M) + whitenedEmpCov μ tau φ M xs ω ↔ (∑ t : Fin n, Z t ω).lambdaMax ≤ 1 / 2 := by
          have : Nonempty (Fin M) := ⟨i0⟩
          have hsymm_sum : (∑ t : Fin n, Z t ω).IsSymm := by
            rw [hsum_eq]; exact (Matrix.isSymm_diagonal _).sub
              (Matrix.isHermitian_iff_isSymm.mp
                (posSemidef_whitenedEmpCov μ tau φ M xs ω).isHermitian)
          rw [hsymm_sum.lambdaMax_le_iff_le_smul_one, Matrix.le_iff, Matrix.le_iff, hsum_eq]
          have hmat : ((1 - D_M) + whitenedEmpCov μ tau φ M xs ω) -
              (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) =
              (1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) -
                (D_M - whitenedEmpCov μ tau φ M xs ω) := by
            ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
          rw [hmat]
        rw [hle_iff] at hω; exact (not_le.mp hω).le
      exact (measureReal_mono h_sub).trans
        (h_bern.trans (exp_resolvent_tail_le hdEff_ge hdelta hn_sample hV_norm hV_dim))

/-! ### 2. Infinite-Dimensional `ℓ²(ℕ)` Vector Bernstein Concentration -/

private lemma tendsto_sum_single_lp2 (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, lp.single 2 i (f i)) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_sum : Summable (fun i : ℕ ↦ f i ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using (lp.memℓp f).summable (by norm_num)
  have h_tail : Tendsto (fun N : ℕ ↦ (∑' i : ℕ, f i ^ 2) - ∑ i ∈ Finset.range N, f i ^ 2)
      atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := ∑' i : ℕ, f i ^ 2)).sub h_sum.hasSum.tendsto_sum_nat; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h_tail.sqrt) (fun _ ↦ norm_nonneg _) fun N ↦ Real.le_sqrt_of_sq_le ?_
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  have h_term (i : ℕ) : ⟪(∑ j ∈ Finset.range N, lp.single 2 j (f j) - f) i,
      (∑ j ∈ Finset.range N, lp.single 2 j (f j) - f) i⟫ =
      if i ∈ Finset.range N then 0 else f i ^ 2 := by
    simp only [lp.coeFn_sub, lp.coeFn_sum, Pi.sub_apply, Finset.sum_apply, lp.coeFn_single,
      Finset.sum_pi_single, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    split_ifs <;> simp [sub_self]
  simp_rw [h_term]
  have h_split : (∑' i : ℕ, if i ∈ Finset.range N then (0 : ℝ) else f i ^ 2) +
      ∑ i ∈ Finset.range N, f i ^ 2 = ∑' i : ℕ, f i ^ 2 := by
    have h_ind : (fun i : ℕ ↦ if i ∈ Finset.range N then (0 : ℝ) else f i ^ 2) =
        ((Finset.range N : Set ℕ)ᶜ).indicator (fun i ↦ f i ^ 2) := by
      ext i; by_cases hi : i < N
      · simp [hi]
      · simp [hi, Set.indicator_of_mem (show i ∈ Set.Ici N from not_lt.mp hi)]
    rw [h_ind, add_comm, ← tsum_subtype ((Finset.range N : Set ℕ)ᶜ) (fun i ↦ f i ^ 2),
      Summable.sum_add_tsum_compl (s := Finset.range N) h_sum]
  linarith

private instance secondCountableTopology_lp2 :
    SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have h_dense : Dense (Submodule.span ℝ (Set.range fun i : ℕ ↦
      @lp.single ℕ (fun _ : ℕ ↦ ℝ) _ _ 2 i (1 : ℝ)) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    intro f
    refine mem_closure_of_tendsto (tendsto_sum_single_lp2 f) (Eventually.of_forall fun N ↦ ?_)
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsm : lp.single 2 i (f i) = f i • (@lp.single ℕ (fun _ : ℕ ↦ ℝ) _ _ 2 i (1 : ℝ)) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hsc, hsd⟩ := (Set.countable_range
    (fun i : ℕ ↦ @lp.single ℕ (fun _ : ℕ ↦ ℝ) _ _ 2 i (1 : ℝ))).isSeparable.span (R := ℝ)
  have h_sep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨⟨s, hsc, fun f ↦ closure_closure (s := s) ▸ closure_mono hsd (h_dense f)⟩⟩
  exact UniformSpace.secondCountable_of_separable _

/-- Infinite-dimensional whitened feature map into `ℓ²(ℕ)` (totalized to `0` if not `ℓ²`). -/
def whitenedLpVec {X : Type*} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ) (x : X) :
    lp (fun _ : ℕ ↦ ℝ) 2 := by
  classical
  exact if h : Memℓp (fun i ↦ Real.sqrt (μ i / (tau + μ i)) * φ i x) 2 then
    ⟨fun i ↦ Real.sqrt (μ i / (tau + μ i)) * φ i x, h⟩ else 0

/-- Definitional unfolding of `whitenedLpVec`. -/
lemma whitenedLpVec_def {X : Type*} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ) (x : X) :
    whitenedLpVec μ tau φ x = by
      classical
      exact if h : Memℓp (fun i ↦ Real.sqrt (μ i / (tau + μ i)) * φ i x) 2 then
        ⟨fun i ↦ Real.sqrt (μ i / (tau + μ i)) * φ i x, h⟩ else 0 := rfl

lemma whitenedLpVec_apply_of_memℓp {X : Type*} (μ : ℕ → ℝ) (tau : ℝ) (φ : ℕ → X → ℝ) (x : X)
    (h : Memℓp (fun i ↦ Real.sqrt (μ i / (tau + μ i)) * φ i x) 2) (i : ℕ) :
    whitenedLpVec μ tau φ x i = Real.sqrt (μ i / (tau + μ i)) * φ i x := by
  classical
  unfold whitenedLpVec; rw [dite_eq_left h]

private lemma memℓp_whitenedLpVec {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {tau : ℝ} (htau : 0 < tau) {φ : ℕ → X → ℝ}
    {x : X} (hφ_x : ∀ i, |φ i x| ≤ 1) :
    Memℓp (fun i ↦ Real.sqrt (μ i / (tau + μ i)) * φ i x) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    (summable_whitenedWeight hμ_nn hμ_sum htau)
  have hw_nn : 0 ≤ μ i / (tau + μ i) := div_nonneg (hμ_nn i) (by linarith [hμ_nn i])
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt hw_nn]
  exact mul_le_of_le_one_right hw_nn (by rw [← sq_abs]; nlinarith [abs_nonneg (φ i x), hφ_x i])

@[simp, grind =]
lemma whitenedLpVec_apply {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {tau : ℝ} (htau : 0 < tau) {φ : ℕ → X → ℝ}
    {x : X} (hφ_x : ∀ i, |φ i x| ≤ 1) (i : ℕ) :
    whitenedLpVec μ tau φ x i = Real.sqrt (μ i / (tau + μ i)) * φ i x :=
  whitenedLpVec_apply_of_memℓp μ tau φ x (memℓp_whitenedLpVec hμ_nn hμ_sum htau hφ_x) i

/-- Norm bound `‖whitenedLpVec μ tau φ x‖ ≤ Real.sqrt (∑' i, μ i / (tau + μ i))`. -/
lemma norm_whitenedLpVec_le {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {tau : ℝ} (htau : 0 < tau) {φ : ℕ → X → ℝ}
    {x : X} (hφ_x : ∀ i, |φ i x| ≤ 1) :
    ‖whitenedLpVec μ tau φ x‖ ≤ Real.sqrt (∑' i, μ i / (tau + μ i)) := by
  refine Real.le_sqrt_of_sq_le ?_; rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  refine (lp.summable_inner _ _).tsum_le_tsum (fun i ↦ ?_)
    (summable_whitenedWeight hμ_nn hμ_sum htau)
  have hw_nn : 0 ≤ μ i / (tau + μ i) := div_nonneg (hμ_nn i) (by linarith [hμ_nn i])
  simp only [whitenedLpVec_apply hμ_nn hμ_sum htau hφ_x, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hw_nn]
  exact mul_le_of_le_one_right hw_nn (by rw [← sq_abs]; nlinarith [abs_nonneg (φ i x), hφ_x i])

/-- Infinite-dimensional RKHS feature map `x ↦ (Real.sqrt (μ i) * φ i x)_i` into `ℓ²(ℕ)`
(totalized to `0` if not `ℓ²`). -/
def rkhsLpVec {X : Type*} (μ : ℕ → ℝ) (φ : ℕ → X → ℝ) (x : X) : lp (fun _ : ℕ ↦ ℝ) 2 := by
  classical
  exact if h : Memℓp (fun i ↦ Real.sqrt (μ i) * φ i x) 2 then
    ⟨fun i ↦ Real.sqrt (μ i) * φ i x, h⟩ else 0

/-- Definitional unfolding of `rkhsLpVec`. -/
lemma rkhsLpVec_def {X : Type*} (μ : ℕ → ℝ) (φ : ℕ → X → ℝ) (x : X) :
    rkhsLpVec μ φ x = by
      classical
      exact if h : Memℓp (fun i ↦ Real.sqrt (μ i) * φ i x) 2 then
        ⟨fun i ↦ Real.sqrt (μ i) * φ i x, h⟩ else 0 := rfl

lemma rkhsLpVec_apply_of_memℓp {X : Type*} (μ : ℕ → ℝ) (φ : ℕ → X → ℝ) (x : X)
    (h : Memℓp (fun i ↦ Real.sqrt (μ i) * φ i x) 2) (i : ℕ) :
    rkhsLpVec μ φ x i = Real.sqrt (μ i) * φ i x := by
  classical
  unfold rkhsLpVec; rw [dite_eq_left h]

private lemma summable_rkhs_diag {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {φ : ℕ → X → ℝ} {x : X} (hφ_x : ∀ i, |φ i x| ≤ 1) :
    Summable (fun i ↦ μ i * φ i x * φ i x) := by
  refine Summable.of_nonneg_of_le
    (fun i ↦ by rw [mul_assoc]; exact mul_nonneg (hμ_nn i) (mul_self_nonneg _))
    (fun i ↦ ?_) hμ_sum
  rw [mul_assoc, ← sq]
  exact mul_le_of_le_one_right (hμ_nn i) (by rw [← sq_abs]; nlinarith [abs_nonneg (φ i x), hφ_x i])

private lemma memℓp_rkhsLpVec_of_hasSum {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    {φ : ℕ → X → ℝ} {x : X} {s : ℝ} (hs : HasSum (fun i ↦ μ i * φ i x * φ i x) s) :
    Memℓp (fun i ↦ Real.sqrt (μ i) * φ i x) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine hs.summable.congr fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, Real.sq_sqrt (hμ_nn i)]; ring

/-- Coordinate evaluation `rkhsLpVec μ φ x i = Real.sqrt (μ i) * φ i x` under diagonal
`HasSum`. -/
lemma rkhsLpVec_apply_of_hasSum {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    {φ : ℕ → X → ℝ} {x : X} {s : ℝ} (hs : HasSum (fun i ↦ μ i * φ i x * φ i x) s) (i : ℕ) :
    rkhsLpVec μ φ x i = Real.sqrt (μ i) * φ i x :=
  rkhsLpVec_apply_of_memℓp μ φ x (memℓp_rkhsLpVec_of_hasSum hμ_nn hs) i

/-- Norm bound `‖rkhsLpVec μ φ x‖ ≤ Real.sqrt κ` whenever
`HasSum (fun i ↦ μ i * φ i x * φ i x) s` with `s ≤ κ`. -/
lemma norm_rkhsLpVec_le_of_hasSum {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    {φ : ℕ → X → ℝ} {x : X} {s κ : ℝ} (hs : HasSum (fun i ↦ μ i * φ i x * φ i x) s)
    (hs_le : s ≤ κ) : ‖rkhsLpVec μ φ x‖ ≤ Real.sqrt κ := by
  refine Real.le_sqrt_of_sq_le ?_; rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  have heq : (∑' i, ⟪rkhsLpVec μ φ x i, rkhsLpVec μ φ x i⟫) = s := by
    rw [← hs.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    simp only [rkhsLpVec_apply_of_hasSum hμ_nn hs, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (hμ_nn i)]
    ring
  exact heq.trans_le hs_le

private lemma memℓp_rkhsLpVec {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {φ : ℕ → X → ℝ} {x : X} (hφ_x : ∀ i, |φ i x| ≤ 1) :
    Memℓp (fun i ↦ Real.sqrt (μ i) * φ i x) 2 :=
  memℓp_rkhsLpVec_of_hasSum hμ_nn (summable_rkhs_diag hμ_nn hμ_sum hφ_x).hasSum

@[simp, grind =]
lemma rkhsLpVec_apply {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {φ : ℕ → X → ℝ} {x : X} (hφ_x : ∀ i, |φ i x| ≤ 1) (i : ℕ) :
    rkhsLpVec μ φ x i = Real.sqrt (μ i) * φ i x :=
  rkhsLpVec_apply_of_memℓp μ φ x (memℓp_rkhsLpVec hμ_nn hμ_sum hφ_x) i

/-- Norm bound `‖rkhsLpVec μ φ x‖ ≤ Real.sqrt κ` whenever `∑' i, μ i * φ i x * φ i x ≤ κ`. -/
lemma norm_rkhsLpVec_le {X : Type*} {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : Summable μ) {φ : ℕ → X → ℝ} {x : X} (hφ_x : ∀ i, |φ i x| ≤ 1)
    {κ : ℝ} (hk_le : ∑' i, μ i * φ i x * φ i x ≤ κ) :
    ‖rkhsLpVec μ φ x‖ ≤ Real.sqrt κ := by
  refine Real.le_sqrt_of_sq_le ?_; rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  refine le_trans (le_of_eq (tsum_congr fun i ↦ ?_)) hk_le
  simp only [rkhsLpVec_apply hμ_nn hμ_sum hφ_x, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
    sq_abs, mul_pow, Real.sq_sqrt (hμ_nn i)]
  ring

private instance measurableSpace_lp2 : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
private instance borelSpace_lp2 : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩

private lemma measurable_lp2_of_coord {X : Type*} [MeasurableSpace X]
    {Φ : X → lp (fun _ : ℕ ↦ ℝ) 2} (hcoord : ∀ i, Measurable (fun x ↦ Φ x i)) : Measurable Φ := by
  refine measurable_of_tendsto_metrizable
    (f := fun N x ↦ ∑ i ∈ Finset.range N, lp.single 2 i (Φ x i)) (fun N ↦ ?_)
    (tendsto_pi_nhds.mpr fun x ↦ tendsto_sum_single_lp2 (Φ x))
  exact Finset.measurable_sum _ fun i _ ↦
    (lp.isometry_single (p := 2) (E := fun _ : ℕ ↦ ℝ) i).continuous.measurable.comp (hcoord i)

private lemma measureReal_lp_vector_bernstein {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure X} [IsProbabilityMeasure D] {n : ℕ} {xs : Fin n → Ω → X}
    (hxs_ind : iIndepFun xs P) (hxs_meas : ∀ t, Measurable (xs t))
    (hxs_law : ∀ t, Measure.map (xs t) P = D)
    {Φ : X → lp (fun _ : ℕ ↦ ℝ) 2} (hΦ_coord : ∀ i, Measurable (fun x ↦ Φ x i))
    {R_Φ : ℝ} (hR_Φ : 0 ≤ R_Φ) (hΦ_bdd : ∀ x, ‖Φ x‖ ≤ R_Φ)
    {r : X → ℝ} (hr_meas : Measurable r) {M_r : ℝ} (hM_r : 0 ≤ M_r) (hr_bdd : ∀ x, |r x| ≤ M_r)
    {c delta : ℝ} (hc : 1 ≤ c) (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) (hn_one : 1 ≤ n) :
    P.real {ω | M_r * R_Φ * (4 / (3 * (n : ℝ)) * Real.log (c / delta) +
        (1 + Real.sqrt (2 * Real.log (c / delta))) / Real.sqrt n) <
      ‖(n : ℝ)⁻¹ • ∑ t : Fin n, r (xs t ω) • Φ (xs t ω) - ∫ x, r x • Φ x ∂D‖} ≤
      delta / c := by
  set B := M_r * R_Φ; have hB_nn : 0 ≤ B := mul_nonneg hM_r hR_Φ
  let Y : X → lp (fun _ : ℕ ↦ ℝ) 2 := fun x ↦ r x • Φ x
  have hY_meas : Measurable Y :=
    continuous_smul.measurable.comp (hr_meas.prodMk (measurable_lp2_of_coord hΦ_coord))
  have hY_bdd (x : X) : ‖Y x‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hr_bdd x) (hΦ_bdd x) (norm_nonneg _) hM_r
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have h_zero (x : X) : Y x = 0 := by rw [← norm_le_zero_iff, hB0]; exact hY_bdd x
    have hemp : {ω | B * (4 / (3 * (n : ℝ)) * Real.log (c / delta) +
          (1 + Real.sqrt (2 * Real.log (c / delta))) / Real.sqrt n) <
        ‖(n : ℝ)⁻¹ • ∑ t : Fin n, Y (xs t ω) - ∫ x, Y x ∂D‖} = ∅ := by
      ext ω; simp [← hB0, h_zero]
    rw [hemp, measureReal_empty]; exact div_nonneg hdelta.1.le (by linarith)
  · set m := ∫ x, Y x ∂D
    have hY_intD : Integrable Y D :=
      Integrable.of_bound hY_meas.aestronglyMeasurable B (Eventually.of_forall hY_bdd)
    have hm_bdd : ‖m‖ ≤ B := (norm_integral_le_integral_norm Y).trans
      ((integral_mono hY_intD.norm (integrable_const B) hY_bdd).trans_eq (by simp))
    let Z : Fin n → Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ω ↦ Y (xs t ω) - m
    have hZ_meas : ∀ t, AEMeasurable (Z t) P :=
      fun t ↦ ((hY_meas.comp (hxs_meas t)).sub_const m).aemeasurable
    have hZ_ind : iIndepFun Z P := hxs_ind.comp (fun _ x ↦ Y x - m) (fun _ ↦ hY_meas.sub_const m)
    have h_map_Y (t : Fin n) : ∫ ω, Y (xs t ω) ∂P = m := by
      dsimp [m]; rw [← hxs_law t]
      exact (integral_map (hxs_meas t).aemeasurable hY_meas.aestronglyMeasurable).symm
    have hZ_mean : ∀ t ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Z t ω ∂P = 0 := fun t _ ↦ by
      have h_int_t : Integrable (fun ω ↦ Y (xs t ω)) P := Integrable.of_bound
        (hY_meas.comp (hxs_meas t)).aestronglyMeasurable B (Eventually.of_forall fun ω ↦ hY_bdd _)
      change ∫ ω, Y (xs t ω) - m ∂P = 0
      rw [integral_sub h_int_t (integrable_const m), integral_const, probReal_univ, one_smul,
        h_map_Y t, sub_self]
    have hZ_bdd : ∀ t ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, ‖Z t ω‖ ≤ 2 * B :=
      fun t _ ↦ Eventually.of_forall fun ω ↦
        (norm_sub_le _ _).trans (by linarith [hY_bdd (xs t ω), hm_bdd])
    have hZ_sq : ∀ t ∈ (Finset.univ : Finset (Fin n)), ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤ B ^ 2 := by
      intro t _
      have h_int_Y : Integrable (fun ω ↦ Y (xs t ω)) P := Integrable.of_bound
        (hY_meas.comp (hxs_meas t)).aestronglyMeasurable B (Eventually.of_forall fun ω ↦ hY_bdd _)
      have h_map_sq : ∫ ω, ‖Y (xs t ω)‖ ^ 2 ∂P = ∫ x, ‖Y x‖ ^ 2 ∂D := by
        rw [← hxs_law t]; exact (integral_map (hxs_meas t).aemeasurable
          (hY_meas.aestronglyMeasurable.norm.pow 2)).symm
      have h_map_in : ∫ ω, ⟪Y (xs t ω), m⟫ ∂P = ⟪m, m⟫ := by
        have hcomm : ∫ ω, ⟪Y (xs t ω), m⟫ ∂P = ⟪∫ ω, Y (xs t ω) ∂P, m⟫ :=
          ((innerSL ℝ).flip m).integral_comp_comm h_int_Y
        rw [hcomm, h_map_Y t]
      have h_exp : (fun ω ↦ ‖Z t ω‖ ^ 2) =
          fun ω ↦ (‖Y (xs t ω)‖ ^ 2 - 2 * ⟪Y (xs t ω), m⟫) + ‖m‖ ^ 2 := by
        ext ω; exact norm_sub_sq_real (Y (xs t ω)) m
      have h1 : Integrable (fun ω ↦ ‖Y (xs t ω)‖ ^ 2) P :=
        Integrable.of_bound (h_int_Y.aestronglyMeasurable.norm.pow 2) (B ^ 2)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hY_bdd (xs t ω)) 2)
      have h2 : Integrable (fun ω ↦ 2 * ⟪Y (xs t ω), m⟫) P :=
        (((innerSL ℝ).flip m).integrable_comp h_int_Y).const_mul 2
      have h12 : Integrable (fun ω ↦ ‖Y (xs t ω)‖ ^ 2 - 2 * ⟪Y (xs t ω), m⟫) P := h1.sub h2
      rw [h_exp, integral_add h12 (integrable_const _), integral_sub h1 h2, integral_const_mul,
        integral_const, probReal_univ, one_smul, h_map_in, real_inner_self_eq_norm_sq, h_map_sq]
      have hY_sq_intD : Integrable (fun x ↦ ‖Y x‖ ^ 2) D :=
        Integrable.of_bound (hY_meas.aestronglyMeasurable.norm.pow 2) (B ^ 2)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hY_bdd x) 2)
      have h_sq_le : ∫ x, ‖Y x‖ ^ 2 ∂D ≤ B ^ 2 := (integral_mono hY_sq_intD
        (integrable_const (B ^ 2)) fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hY_bdd x) 2).trans_eq
        (by simp)
      linarith [sq_nonneg ‖m‖]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_one
    have hV_pos : 0 < (#(Finset.univ : Finset (Fin n)) : ℝ) * B ^ 2 := by
      rw [Finset.card_univ, Fintype.card_fin]; positivity
    have hc_pos : 0 < c := by linarith
    set L := Real.log (c / delta)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hdelta.1).mpr (by linarith [hdelta.2]))
    set u := B * (Real.sqrt (2 * (n : ℝ) * L) + (4 / 3 : ℝ) * L)
    have h_bern :=
      PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein
        hZ_ind hZ_meas (s := Finset.univ) (μ := 2 * B) (σ := B) (u := u)
        hZ_mean hZ_bdd hZ_sq hV_pos (by positivity)
    have h_exp_le : Real.exp (-(u ^ 2) /
        (2 * ((#(Finset.univ : Finset (Fin n)) : ℝ) * B ^ 2 + (2 * B) * u / 3))) ≤ delta / c := by
      simp only [Finset.card_univ, Fintype.card_fin]
      have h_denom_pos : 0 < 2 * ((n : ℝ) * B ^ 2 + (2 * B) * u / 3) := by positivity
      have h_ineq : L ≤ u ^ 2 / (2 * ((n : ℝ) * B ^ 2 + (2 * B) * u / 3)) := by
        rw [le_div_iff₀ h_denom_pos]
        have hsq : Real.sqrt (2 * (n : ℝ) * L) ^ 2 = 2 * (n : ℝ) * L := Real.sq_sqrt (by positivity)
        have h_ident : u ^ 2 - 2 * ((n : ℝ) * B ^ 2 + (2 * B) * u / 3) * L =
            (4 / 3 : ℝ) * B ^ 2 * L * Real.sqrt (2 * (n : ℝ) * L) := by
          calc u ^ 2 - 2 * ((n : ℝ) * B ^ 2 + (2 * B) * u / 3) * L
              = B ^ 2 * (Real.sqrt (2 * (n : ℝ) * L) ^ 2 +
                  (4 / 3 : ℝ) * L * Real.sqrt (2 * (n : ℝ) * L) - 2 * (n : ℝ) * L) := by
                dsimp [u]; ring
            _ = (4 / 3 : ℝ) * B ^ 2 * L * Real.sqrt (2 * (n : ℝ) * L) := by rw [hsq]; ring
        linarith [(by positivity : 0 ≤ (4 / 3 : ℝ) * B ^ 2 * L * Real.sqrt (2 * (n : ℝ) * L))]
      have h_exp_L : Real.exp (-L) = delta / c := by
        dsimp [L]; rw [Real.exp_neg, Real.exp_log (div_pos hc_pos hdelta.1), inv_div]
      exact (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg h_ineq)).trans_eq h_exp_L
    have h_sub : {ω | B * (4 / (3 * (n : ℝ)) * L + (1 + Real.sqrt (2 * L)) / Real.sqrt n) <
          ‖(n : ℝ)⁻¹ • ∑ t : Fin n, Y (xs t ω) - m‖} ⊆
        {ω | Real.sqrt ((#(Finset.univ : Finset (Fin n)) : ℝ) * B ^ 2) + u ≤
          ‖∑ t ∈ (Finset.univ : Finset (Fin n)), Z t ω‖} := by
      intro ω hω; simp only [mem_ofPred_eq, Finset.card_univ, Fintype.card_fin] at hω ⊢
      have h_sum_eq : (n : ℝ)⁻¹ • ∑ t : Fin n, Y (xs t ω) - m =
          (n : ℝ)⁻¹ • ∑ t : Fin n, Z t ω := by
        simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
      rw [h_sum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
        inv_mul_eq_div, lt_div_iff₀ hn_pos] at hω
      have h_thresh : (n : ℝ) * (B * (4 / (3 * (n : ℝ)) * L +
          (1 + Real.sqrt (2 * L)) / Real.sqrt n)) = Real.sqrt ((n : ℝ) * B ^ 2) + u := by
        dsimp [u]; rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hB_nn,
          Real.sqrt_mul (by positivity : 0 ≤ 2 * (n : ℝ)) L,
          Real.sqrt_mul (by norm_num) (n : ℝ), Real.sqrt_mul (by norm_num) L]
        have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
        calc (n : ℝ) * (B * (4 / (3 * (n : ℝ)) * L +
              (1 + Real.sqrt 2 * Real.sqrt L) / Real.sqrt n))
            = B * ((4 / 3 : ℝ) * L * ((n : ℝ) / n) +
                (1 + Real.sqrt 2 * Real.sqrt L) * ((Real.sqrt n ^ 2) / Real.sqrt n)) := by
              rw [hsq_n]; ring
          _ = Real.sqrt n * B +
                B * (Real.sqrt 2 * Real.sqrt n * Real.sqrt L + (4 / 3 : ℝ) * L) := by
              rw [div_self hn_pos.ne', sq, mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hn_pos)]
              ring
      linarith
    exact (measureReal_mono h_sub).trans (h_bern.trans h_exp_le)

/-- **Infinite-Dimensional Whitened Vector Bernstein Concentration**: for `n ≥ 1` i.i.d. samples
`xs` from `D`, measurable bounded features `φ` (`|φ i x| ≤ 1`), summable nonnegative `μ`,
`tau > 0`, and bounded measurable `r` (`|r x| ≤ M_r`), for any `delta ∈ (0, 1)`,
the empirical average of `r (xs t ω) • whitenedLpVec μ tau φ (xs t ω)` concentrates around its
mean within `M_r * √dEff * (4/(3n) * log(3/delta) + (1 + √(2 log(3/delta)))/√n)` except on
probability at most `delta / 3`. -/
theorem measureReal_whitened_vector_bernstein {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure X} [IsProbabilityMeasure D] {n : ℕ} {xs : Fin n → Ω → X}
    (hxs_ind : iIndepFun xs P) (hxs_meas : ∀ t, Measurable (xs t))
    (hxs_law : ∀ t, Measure.map (xs t) P = D)
    {φ : ℕ → X → ℝ} (hφ_meas : ∀ i, Measurable (φ i)) (hφ_bdd : ∀ i x, |φ i x| ≤ 1)
    {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : Summable μ) {tau : ℝ} (htau : 0 < tau)
    {r : X → ℝ} (hr_meas : Measurable r) {M_r : ℝ} (hM_r : 0 ≤ M_r) (hr_bdd : ∀ x, |r x| ≤ M_r)
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) (hn_one : 1 ≤ n) :
    P.real {ω | M_r * Real.sqrt (∑' i, μ i / (tau + μ i)) *
        (4 / (3 * (n : ℝ)) * Real.log (3 / delta) +
          (1 + Real.sqrt (2 * Real.log (3 / delta))) / Real.sqrt n) <
      ‖(n : ℝ)⁻¹ • ∑ t : Fin n, r (xs t ω) • whitenedLpVec μ tau φ (xs t ω) -
        ∫ x, r x • whitenedLpVec μ tau φ x ∂D‖} ≤ delta / 3 :=
  measureReal_lp_vector_bernstein hxs_ind hxs_meas hxs_law (fun i ↦ by
      simp_rw [whitenedLpVec_apply hμ_nn hμ_sum htau (fun j ↦ hφ_bdd j _)]
      exact (hφ_meas i).const_mul _)
    (Real.sqrt_nonneg _) (fun x ↦ norm_whitenedLpVec_le hμ_nn hμ_sum htau (fun i ↦ hφ_bdd i x))
    hr_meas hM_r hr_bdd (by norm_num) hdelta hn_one

/-- **Plain RKHS Vector Bernstein Concentration**: for `n ≥ 1` i.i.d. samples `xs` from `D`,
measurable bounded features `φ` (`|φ i x| ≤ 1`), summable nonnegative `μ`, kernel
`k x y = ∑' i, μ i * φ i x * φ i y` with `k x x ≤ κ` (`0 ≤ κ`), and bounded measurable `r`
(`|r x| ≤ M_r`), for any `delta ∈ (0, 1)`, the empirical average of
`r (xs t ω) • rkhsLpVec μ φ (xs t ω)` concentrates around its mean within
`M_r * √κ * (4/(3n) * log(2/delta) + (1 + √(2 log(2/delta)))/√n)` except on probability at
most `delta / 2`. -/
theorem measureReal_rkhs_vector_bernstein {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure X} [IsProbabilityMeasure D] {n : ℕ} {xs : Fin n → Ω → X}
    (hxs_ind : iIndepFun xs P) (hxs_meas : ∀ t, Measurable (xs t))
    (hxs_law : ∀ t, Measure.map (xs t) P = D)
    {φ : ℕ → X → ℝ} (hφ_meas : ∀ i, Measurable (φ i)) (hφ_bdd : ∀ i x, |φ i x| ≤ 1)
    {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : Summable μ)
    {k : X → X → ℝ} (hk : ∀ x y, k x y = ∑' i, μ i * φ i x * φ i y)
    {κ : ℝ} (hκ : 0 ≤ κ) (hk_le : ∀ x, k x x ≤ κ)
    {r : X → ℝ} (hr_meas : Measurable r) {M_r : ℝ} (hM_r : 0 ≤ M_r) (hr_bdd : ∀ x, |r x| ≤ M_r)
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) (hn_one : 1 ≤ n) :
    P.real {ω | M_r * Real.sqrt κ *
        (4 / (3 * (n : ℝ)) * Real.log (2 / delta) +
          (1 + Real.sqrt (2 * Real.log (2 / delta))) / Real.sqrt n) <
      ‖(n : ℝ)⁻¹ • ∑ t : Fin n, r (xs t ω) • rkhsLpVec μ φ (xs t ω) -
        ∫ x, r x • rkhsLpVec μ φ x ∂D‖} ≤ delta / 2 :=
  measureReal_lp_vector_bernstein hxs_ind hxs_meas hxs_law (fun i ↦ by
      simp_rw [rkhsLpVec_apply hμ_nn hμ_sum (fun j ↦ hφ_bdd j _)]
      exact (hφ_meas i).const_mul _)
    (by rw [← Real.sqrt_zero]; exact Real.sqrt_le_sqrt hκ)
    (fun x ↦ norm_rkhsLpVec_le hμ_nn hμ_sum (fun i ↦ hφ_bdd i x) ((hk x x).symm ▸ hk_le x))
    hr_meas hM_r hr_bdd (by norm_num) hdelta hn_one

/-- **Plain RKHS Vector Bernstein Concentration (`HasSum` form)**: for `n ≥ 1` i.i.d. samples
`xs` from `D`, measurable features `φ`, nonnegative `μ`, kernel series
`HasSum (fun i ↦ μ i * φ i x * φ i y) (k x y)` with `k x x ≤ κ` (`0 ≤ κ`), and bounded
measurable `r` (`|r x| ≤ M_r`), for any `delta ∈ (0, 1)`, the empirical average of
`r (xs t ω) • rkhsLpVec μ φ (xs t ω)` concentrates around its mean within
`M_r * √κ * (4/(3n) * log(2/delta) + (1 + √(2 log(2/delta)))/√n)` except on probability at
most `delta / 2`. -/
theorem measureReal_rkhs_vector_bernstein_of_hasSum {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure X} [IsProbabilityMeasure D] {n : ℕ} {xs : Fin n → Ω → X}
    (hxs_ind : iIndepFun xs P) (hxs_meas : ∀ t, Measurable (xs t))
    (hxs_law : ∀ t, Measure.map (xs t) P = D)
    {φ : ℕ → X → ℝ} (hφ_meas : ∀ i, Measurable (φ i))
    {μ : ℕ → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    {k : X → X → ℝ} (hk : ∀ x y, HasSum (fun i ↦ μ i * φ i x * φ i y) (k x y))
    {κ : ℝ} (hκ : 0 ≤ κ) (hk_le : ∀ x, k x x ≤ κ)
    {r : X → ℝ} (hr_meas : Measurable r) {M_r : ℝ} (hM_r : 0 ≤ M_r) (hr_bdd : ∀ x, |r x| ≤ M_r)
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) (hn_one : 1 ≤ n) :
    P.real {ω | M_r * Real.sqrt κ *
        (4 / (3 * (n : ℝ)) * Real.log (2 / delta) +
          (1 + Real.sqrt (2 * Real.log (2 / delta))) / Real.sqrt n) <
      ‖(n : ℝ)⁻¹ • ∑ t : Fin n, r (xs t ω) • rkhsLpVec μ φ (xs t ω) -
        ∫ x, r x • rkhsLpVec μ φ x ∂D‖} ≤ delta / 2 :=
  measureReal_lp_vector_bernstein hxs_ind hxs_meas hxs_law (fun i ↦ by
      have h_eq : (fun x ↦ rkhsLpVec μ φ x i) = fun x ↦ Real.sqrt (μ i) * φ i x :=
        funext fun x ↦ rkhsLpVec_apply_of_hasSum hμ_nn (hk x x) i
      rw [h_eq]; exact (hφ_meas i).const_mul _)
    (by rw [← Real.sqrt_zero]; exact Real.sqrt_le_sqrt hκ)
    (fun x ↦ norm_rkhsLpVec_le_of_hasSum hμ_nn (hk x x) (hk_le x))
    hr_meas hM_r hr_bdd (by norm_num) hdelta hn_one

end Papers.arxiv_2605_05967
