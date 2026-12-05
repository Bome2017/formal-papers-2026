module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06723.HadamardComparison
public import Papers.arxiv_2607_06723.SpdDistanceCalculus
public import Papers.arxiv_2607_06723.SpdMetricGeometry
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Block-Diagonal Hidden-Fiber Calculus and Posterior Residual Certificates

This module formalizes the block-diagonal hidden-fiber embedding
$S \\mapsto \\mathrm{diag}(M, \\rho S)$ on $\\mathrm{Fin}\\, m \\oplus \\mathrm{Fin}\\, n$, its
whitened trace-free residual $W(S) = \\mathcal{R}_{22}(S)^\\circ$, geodesic first and second
derivatives with $\\psi(D/\\sqrt{2})$ comparison bounds, existence and uniqueness of the fiber
minimizer, the normal equation $W(S_\\star) = 0$, and the sharp posterior distance and
optimality-gap certificates under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_06723.blockDiagSPD`, `Papers.arxiv_2607_06723.blockFiberObj`,
  `Papers.arxiv_2607_06723.blockWhitenedResidual`,
  `Papers.arxiv_2607_06723.detOneGeodesicStep`: block-diagonal embedding, hidden-fiber
  half-squared-distance objective, whitened trace-free residual, and determinant-one geodesic step.
* `Papers.arxiv_2607_06723.contDiff_blockFiberObj_step`,
  `Papers.arxiv_2607_06723.hasDerivAt_blockFiberObj_step`,
  `Papers.arxiv_2607_06723.deriv2_blockFiberObj_step_bounds`,
  `Papers.arxiv_2607_06723.blockDiagSPD_geodesic`: real-analyticity, exact directional
  derivative, two-sided $\\psi(D/\\sqrt{2})$ Hessian comparison along hidden geodesics, and
  block-diagonal geodesic splitting.
* `Papers.arxiv_2607_06723.existsUnique_min_blockFiberObj`,
  `Papers.arxiv_2607_06723.blockFiberMinimizer`,
  `Papers.arxiv_2607_06723.blockWhitenedResidual_eq_zero_iff`,
  `Papers.arxiv_2607_06723.dist_le_frobNorm_blockWhitenedResidual`,
  `Papers.arxiv_2607_06723.blockFiberObj_sub_min_bounds`: unique hidden minimizer, normal
  equation, and sharp posterior distance and optimality-gap certificates.

## Source correspondence

* `sections/06_spd_action_bundle.tex` &
  `appendix/b_action_bundle.tex`:
  `\`, `\`,
  `\`, `\`:
  `blockDiagSPD`, `blockFiberObj`, `blockWhitenedResidual`, `existsUnique_min_blockFiberObj`,
  `blockWhitenedResidual_eq_zero_iff`, `dist_le_frobNorm_blockWhitenedResidual`,
  `blockFiberObj_sub_min_bounds`.
* `sections/05_certified_solver.tex` &
  `appendix/f_solver_recovery_proofs.tex`:
  `\`, `\`,
  `\`, `\`:
  `hasDerivAt_blockFiberObj_step`, `deriv2_blockFiberObj_step_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2607_06723

open Matrix.PosDefMatrix (frobNorm)
open NormedSpace (exp)

/-! ### Private matrix-norm and symmetry helpers -/

private lemma isHermitian_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.eq

private lemma isHermitian_of_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    M.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hM

private lemma isHermitian_smul_real {ι : Type*} {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ℝ) : (c • H).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]

private lemma isHermitian_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (cfc Real.log M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)

private lemma posDef_symm_conj_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S P : Matrix ι ι ℝ} (hS : S.IsHermitian) (hSu : IsUnit S) (hP : P.PosDef) :
    (S * P * S).PosDef := by
  have hS_tr : Sᴴ = S := hS.eq
  nth_rw 1 [← hS_tr]
  exact hP.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hSu)

private lemma frobNorm_sq_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    frobNorm M ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNormSq_def]

private lemma eq_zero_of_frobNorm_eq_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (h : frobNorm M = 0) : M = 0 := by
  have hsum : ∑ i, ∑ j, M i j ^ 2 = 0 := by rw [← frobNorm_sq_eq_sum, h, sq, zero_mul]
  ext i j
  exact sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))
    j (Finset.mem_univ j)

open scoped InnerProductSpace RealInnerProductSpace in
private lemma abs_trace_transpose_mul_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    |(Aᵀ * B).trace| ≤ frobNorm A * frobNorm B := by
  let toE (M : Matrix ι ι ℝ) : EuclideanSpace ℝ (ι × ι) :=
    (WithLp.equiv 2 (ι × ι → ℝ)).symm fun p ↦ M p.1 p.2
  have hfrob (M : Matrix ι ι ℝ) : frobNorm M = ‖toE M‖ := by
    rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def,
      EuclideanSpace.norm_eq (toE M), Fintype.sum_prod_type]
    simp [toE, Real.norm_eq_abs, sq_abs]
  have htr : (Aᵀ * B).trace = inner ℝ (toE A) (toE B) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [toE, WithLp.equiv_symm_apply, Pi.star_apply, star_trivial, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [htr, hfrob A, hfrob B]; exact abs_real_inner_le_norm (toE A) (toE B)

/-! ### 3. Block-diagonal hidden-fiber calculus on `Fin m ⊕ Fin n` -/

section BlockFiberCalculus

private lemma posDef_fromBlocks_diag {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  let : NormedAlgebra ℚ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  rw [← hA.exp_cfc_log, ← hD.exp_cfc_log, ← Matrix.exp_fromBlocks_diagonal]
  exact (Matrix.IsHermitian.fromBlocks (isHermitian_cfc_log A) (by simp)
    (isHermitian_cfc_log D)).posDef_exp

private lemma cfc_log_fromBlocks_diag {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    cfc Real.log (fromBlocks A 0 0 D) = fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D) := by
  let : NormedAlgebra ℚ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  have hh : (fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D)).IsHermitian :=
    Matrix.IsHermitian.fromBlocks (isHermitian_cfc_log A) (by simp) (isHermitian_cfc_log D)
  rw [← show exp (fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D)) = fromBlocks A 0 0 D by
    rw [Matrix.exp_fromBlocks_diagonal, hA.exp_cfc_log, hD.exp_cfc_log], hh.cfc_log_exp]

private lemma rpow_fromBlocks_diag {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hD : D.PosDef) (s : ℝ) :
    (fromBlocks A 0 0 D) ^ s = fromBlocks (A ^ s) 0 0 (D ^ s) := by
  let : NormedAlgebra ℚ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  rw [(posDef_fromBlocks_diag hA hD).rpow_eq_exp_smul_cfc_log, cfc_log_fromBlocks_diag hA hD,
    show s • fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D) =
      fromBlocks (s • cfc Real.log A) 0 0 (s • cfc Real.log D) by ext (i | i) (j | j) <;> simp,
    Matrix.exp_fromBlocks_diagonal, ← hA.rpow_eq_exp_smul_cfc_log, ← hD.rpow_eq_exp_smul_cfc_log]

private lemma rpow_pos_smul_posDef {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (s : ℝ) : (ρ • P) ^ s = (ρ ^ s) • (P ^ s) := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := TauCeti.normedAlgebraRatOfReal
  have hlog : cfc Real.log (ρ • P) = Real.log ρ • (1 : Matrix (Fin n) (Fin n) ℝ) +
      cfc Real.log P := by
    have hh : (Real.log ρ • (1 : Matrix (Fin n) (Fin n) ℝ) + cfc Real.log P).IsHermitian :=
      (isHermitian_smul_real isHermitian_one (Real.log ρ)).add (isHermitian_cfc_log P)
    rw [← show exp (Real.log ρ • (1 : Matrix (Fin n) (Fin n) ℝ) + cfc Real.log P) = ρ • P by
      rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
        NormedSpace.exp_real_smul_one, Real.exp_log hρ, hP.exp_cfc_log, smul_mul_assoc,
        Matrix.one_mul], hh.cfc_log_exp]
  rw [(hP.smul hρ).rpow_eq_exp_smul_cfc_log, hlog, smul_add, smul_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    NormedSpace.exp_real_smul_one, mul_comm s (Real.log ρ), ← Real.rpow_def_of_pos hρ,
    ← hP.rpow_eq_exp_smul_cfc_log, smul_mul_assoc, Matrix.one_mul]

private lemma frobNorm_fromBlocks_zero {m n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0 Z) = frobNorm Z := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def,
    PosDefMatrix.frobNormSq_def]
  congr 1; simp [Fintype.sum_sum_type]

/-- Block-diagonal embedding $S \mapsto \mathrm{diag}(M, \rho S)$ of `DetOneSPD n` into
`PosDefMatrix (Fin m ⊕ Fin n)` for $M \in \mathrm{SPD}^m$ and $\rho > 0$. -/
def blockDiagSPD {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (S : DetOneSPD n) : PosDefMatrix (Fin m ⊕ Fin n) :=
  ⟨fromBlocks (M : Matrix (Fin m) (Fin m) ℝ) 0 0 (ρ • (S : Matrix (Fin n) (Fin n) ℝ)),
    posDef_fromBlocks_diag M.prop (S.toPosDef.prop.smul hρ)⟩

/-- Definitional matrix equality for `blockDiagSPD`. -/
theorem blockDiagSPD_def {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (S : DetOneSPD n) :
    (blockDiagSPD M ρ hρ S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) =
      fromBlocks (M : Matrix (Fin m) (Fin m) ℝ) 0 0
        (ρ • (S : Matrix (Fin n) (Fin n) ℝ)) := by rfl

@[simp]
theorem coe_blockDiagSPD {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (S : DetOneSPD n) :
    (blockDiagSPD M ρ hρ S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) =
      fromBlocks (M : Matrix (Fin m) (Fin m) ℝ) 0 0
        (ρ • (S : Matrix (Fin n) (Fin n) ℝ)) := by rfl

private lemma cfc_log_blockDiagSPD_whitened {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ)
    (hρ : 0 < ρ) (S₁ S₂ : DetOneSPD n) :
    cfc Real.log ((blockDiagSPD M ρ hρ S₁).val ^ (-(1 / 2 : ℝ)) *
        (blockDiagSPD M ρ hρ S₂).val * (blockDiagSPD M ρ hρ S₁).val ^ (-(1 / 2 : ℝ))) =
      fromBlocks 0 0 0
        (cfc Real.log (S₁.toPosDef.val ^ (-(1 / 2 : ℝ)) * S₂.toPosDef.val *
          S₁.toPosDef.val ^ (-(1 / 2 : ℝ)))) := by
  rw [coe_blockDiagSPD, coe_blockDiagSPD, rpow_fromBlocks_diag M.prop (S₁.toPosDef.prop.smul hρ),
    rpow_pos_smul_posDef hρ S₁.toPosDef.prop, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hM1 : M.val ^ (-(1 / 2 : ℝ)) * M.val * M.val ^ (-(1 / 2 : ℝ)) = 1 := by
    have h := congrArg PosDefMatrix.val M.congr_invSqrt_self
    rwa [PosDefMatrix.coe_congr, PosDefMatrix.coe_one, isHermitian_transpose_eq M.invSqrt.prop.1,
      PosDefMatrix.coe_invSqrt] at h
  have hρ1 : ρ ^ (-(1 / 2 : ℝ)) * (ρ * ρ ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [← mul_assoc, ← Real.rpow_add_one hρ.ne', ← Real.rpow_add hρ]; norm_num
  have hS_pos : (S₁.toPosDef.val ^ (-(1 / 2 : ℝ)) * S₂.toPosDef.val *
      S₁.toPosDef.val ^ (-(1 / 2 : ℝ))).PosDef := by
    rw [← PosDefMatrix.coe_invSqrt S₁.toPosDef]
    exact posDef_symm_conj_isUnit S₁.toPosDef.invSqrt.prop.1 S₁.toPosDef.invSqrt.prop.isUnit
      S₂.toPosDef.prop
  have hlog1 : cfc Real.log (1 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
    rw [show (1 : Matrix (Fin m) (Fin m) ℝ) = exp (0 : Matrix (Fin m) (Fin m) ℝ) by simp,
      (isHermitian_zero : (0 : Matrix (Fin m) (Fin m) ℝ).IsHermitian).cfc_log_exp]
  rw [hM1, show (ρ ^ (-(1 / 2 : ℝ)) • (S₁.toPosDef.val ^ (-(1 / 2 : ℝ)))) * (ρ • S₂.toPosDef.val) *
      (ρ ^ (-(1 / 2 : ℝ)) • (S₁.toPosDef.val ^ (-(1 / 2 : ℝ)))) =
      S₁.toPosDef.val ^ (-(1 / 2 : ℝ)) * S₂.toPosDef.val * S₁.toPosDef.val ^ (-(1 / 2 : ℝ)) by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hρ1, one_smul],
    cfc_log_fromBlocks_diag Matrix.PosDef.one hS_pos, hlog1]

/-- The block-diagonal embedding `blockDiagSPD M ρ hρ` preserves affine-invariant distance. -/
theorem dist_blockDiagSPD {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (S₁ S₂ : DetOneSPD n) :
    dist (blockDiagSPD M ρ hρ S₁) (blockDiagSPD M ρ hρ S₂) = dist S₁ S₂ := by
  rw [PosDefMatrix.dist_def, DetOneSPD.dist_def, PosDefMatrix.dist_def,
    cfc_log_blockDiagSPD_whitened M ρ hρ S₁ S₂, frobNorm_fromBlocks_zero]

/-- The block-diagonal hidden-fiber objective
$f(S) = \frac{1}{2} d_{\mathrm{AI}}(R_0, \mathrm{diag}(M, \rho S))^2$. -/
def blockFiberObj {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) : ℝ :=
  (1 / 2 : ℝ) * dist R₀ (blockDiagSPD M ρ hρ S) ^ 2

/-- Definitional equality for `blockFiberObj`. -/
theorem blockFiberObj_def {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    blockFiberObj M ρ hρ R₀ S = (1 / 2 : ℝ) * dist R₀ (blockDiagSPD M ρ hρ S) ^ 2 := by rfl

@[simp]
theorem blockFiberObj_apply {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    blockFiberObj M ρ hρ R₀ S = (1 / 2 : ℝ) * dist R₀ (blockDiagSPD M ρ hρ S) ^ 2 := by rfl

/-- The trace-free symmetric whitened residual $W(S) = \mathcal{R}_{22}(S)^\circ$ of the
block-diagonal fiber objective at $S \in \mathscr{P}_n$. -/
def blockWhitenedResidual {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ :=
  let Q := blockDiagSPD M ρ hρ S
  let R₂₂ := (cfc Real.log
    ((Q.invSqrt : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
      (R₀ : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
      (Q.invSqrt : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ))).toBlocks₂₂
  R₂₂ - (R₂₂.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional equality for `blockWhitenedResidual`. -/
theorem blockWhitenedResidual_def {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    blockWhitenedResidual M ρ hρ R₀ S =
      let Q := blockDiagSPD M ρ hρ S
      let R₂₂ := (cfc Real.log
        ((Q.invSqrt : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
          (R₀ : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
          (Q.invSqrt : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ))).toBlocks₂₂
      R₂₂ - (R₂₂.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- `blockWhitenedResidual M ρ hρ R₀ S` is a symmetric (`IsHermitian`) matrix. -/
theorem isHermitian_blockWhitenedResidual {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ)
    (hρ : 0 < ρ) (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    (blockWhitenedResidual M ρ hρ R₀ S).IsHermitian := by
  rw [blockWhitenedResidual_def]; dsimp only
  let Q := blockDiagSPD M ρ hρ S
  let R := cfc Real.log (Q.invSqrt.val * R₀.val * Q.invSqrt.val)
  have hR : Rᵀ = R := isHermitian_transpose_eq (isHermitian_cfc_log _)
  have hR22 : R.toBlocks₂₂.IsHermitian := isHermitian_of_transpose_eq <| by
    ext i j
    simpa [Matrix.toBlocks₂₂] using congrArg (fun A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ ↦
      A (Sum.inr i) (Sum.inr j)) hR
  exact hR22.sub (isHermitian_smul_real isHermitian_one _)

/-- `blockWhitenedResidual M ρ hρ R₀ S` has zero trace. -/
@[simp]
theorem trace_blockWhitenedResidual {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    (blockWhitenedResidual M ρ hρ R₀ S).trace = 0 := by
  rw [blockWhitenedResidual_def]; dsimp only
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.trace]
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_self]

/-- Geodesic step $t \mapsto S^{1/2} \exp(t Z) S^{1/2}$ on `DetOneSPD n` along a symmetric
trace-free whitened velocity $Z$. -/
def detOneGeodesicStep {n : ℕ} (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsHermitian) (htr : Z.trace = 0) (t : ℝ) : DetOneSPD n :=
  ⟨spdGeodesicCurve S.toPosDef Z hZ t, by
    have hsqrt_det : S.toPosDef.sqrt.val.det = 1 := by
      rw [PosDefMatrix.coe_sqrt, S.toPosDef.prop.posSemidef.det_rpow]; simp [S.det_eq_one]
    rw [coe_spdGeodesicCurve, Matrix.det_mul, Matrix.det_mul, hsqrt_det,
      det_exp_of_isHermitian (isHermitian_smul_real hZ t), Matrix.trace_smul, smul_eq_mul,
      htr, mul_zero, Real.exp_zero, one_mul, mul_one]⟩

/-- Definitional equality for `detOneGeodesicStep`. -/
theorem detOneGeodesicStep_def {n : ℕ} (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsHermitian) (htr : Z.trace = 0) (t : ℝ) :
    ((detOneGeodesicStep S Z hZ htr t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ) =
      (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * exp (t • Z) *
        (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) :=
  coe_spdGeodesicCurve S.toPosDef Z hZ t

@[simp]
theorem coe_detOneGeodesicStep {n : ℕ} (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsHermitian) (htr : Z.trace = 0) (t : ℝ) :
    ((detOneGeodesicStep S Z hZ htr t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ) =
      (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * exp (t • Z) *
        (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) :=
  coe_spdGeodesicCurve S.toPosDef Z hZ t

@[simp]
theorem detOneGeodesicStep_zero {n : ℕ} (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsHermitian) (htr : Z.trace = 0) :
    detOneGeodesicStep S Z hZ htr 0 = S := by
  apply DetOneSPD.ext; exact spdGeodesicCurve_zero S.toPosDef Z hZ

/-- Distance along `detOneGeodesicStep S Z hZ htr` equals $|t - s| \|Z\|_F$. -/
theorem dist_detOneGeodesicStep {n : ℕ} (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsHermitian) (htr : Z.trace = 0) (s t : ℝ) :
    dist (detOneGeodesicStep S Z hZ htr s) (detOneGeodesicStep S Z hZ htr t) =
      |t - s| * frobNorm Z := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := TauCeti.normedAlgebraRatOfReal
  rw [DetOneSPD.dist_def]
  let Snh : Matrix (Fin n) (Fin n) ℝ := S.toPosDef.invSqrt
  have hSnh : IsUnit Snh := S.toPosDef.invSqrt.prop.isUnit
  have hcongr (r : ℝ) : PosDefMatrix.congr Snh hSnh (detOneGeodesicStep S Z hZ htr r).toPosDef =
      spdGeodesicCurve 1 Z hZ r := by
    ext : 1
    rw [PosDefMatrix.coe_congr, coe_spdGeodesicCurve_one,
      isHermitian_transpose_eq S.toPosDef.invSqrt.prop.1, coe_detOneGeodesicStep]
    dsimp only [Snh]; simp only [← Matrix.mul_assoc]
    rw [S.toPosDef.invSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_assoc,
      S.toPosDef.sqrt_mul_invSqrt, Matrix.mul_one]
  rw [← PosDefMatrix.dist_congr Snh hSnh, hcongr s, hcongr t, PosDefMatrix.dist_def,
    coe_spdGeodesicCurve_one, coe_spdGeodesicCurve_one,
    (isHermitian_smul_real hZ s).posDef_exp.rpow_eq_exp_smul_cfc_log,
    (isHermitian_smul_real hZ s).cfc_log_exp, smul_smul, ← NormedSpace.exp_add_smul,
    ← NormedSpace.exp_add_smul, show -(1 / 2 : ℝ) * s + t + -(1 / 2 : ℝ) * s = t - s by ring,
    (isHermitian_smul_real hZ (t - s)).cfc_log_exp, PosDefMatrix.frobNorm_def,
    PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def, PosDefMatrix.frobNormSq_def,
    show (∑ i, ∑ j, ((t - s) • Z) i j ^ 2) = (t - s) ^ 2 * ∑ i, ∑ j, Z i j ^ 2 by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma blockDiagSPD_detOneGeodesicStep {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ)
    (hρ : 0 < ρ) (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ) (hZ : Z.IsHermitian)
    (htr : Z.trace = 0) (t : ℝ) :
    blockDiagSPD M ρ hρ (detOneGeodesicStep S Z hZ htr t) =
      spdGeodesicCurve (blockDiagSPD M ρ hρ S)
        (fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0 Z)
        (Matrix.IsHermitian.fromBlocks isHermitian_zero (by simp) hZ) t := by
  let : NormedAlgebra ℚ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  ext : 1
  rw [coe_blockDiagSPD, coe_detOneGeodesicStep, coe_spdGeodesicCurve,
    PosDefMatrix.coe_sqrt (blockDiagSPD M ρ hρ S), coe_blockDiagSPD,
    rpow_fromBlocks_diag M.prop (S.toPosDef.prop.smul hρ),
    rpow_pos_smul_posDef hρ S.toPosDef.prop,
    show t • fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0 Z = fromBlocks 0 0 0 (t • Z) by
      ext (i | i) (j | j) <;> simp,
    Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_zero, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  rw [show M.val ^ (1 / 2 : ℝ) * M.val ^ (1 / 2 : ℝ) = M.val by
      rw [← PosDefMatrix.coe_sqrt, M.sqrt_mul_sqrt], ← PosDefMatrix.coe_sqrt S.toPosDef]
  congr 1
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
    show ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) = ρ by rw [← Real.rpow_add hρ]; norm_num]

/-- Real-analyticity of `t ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S Z hZ htr t)`. -/
theorem contDiff_blockFiberObj_step {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsHermitian) (htr : Z.trace = 0) :
    ContDiff ℝ ω (fun t ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S Z hZ htr t)) := by
  rw [show (fun t ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S Z hZ htr t)) =
      halfDistSqCurve R₀ (blockDiagSPD M ρ hρ S)
        (fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0 Z)
        (Matrix.IsHermitian.fromBlocks isHermitian_zero (by simp) hZ) by
    funext t; rw [blockFiberObj_apply, blockDiagSPD_detOneGeodesicStep, halfDistSqCurve_apply]]
  exact contDiff_halfDistSqCurve _ _ _ _

/-- **First derivative of the block-diagonal fiber objective along a trace-free geodesic step.**
Along $t \mapsto S^{1/2} \exp(t Z) S^{1/2}$ ($\mathrm{tr}\, Z = 0$), the derivative of
`blockFiberObj M ρ hρ R₀` at $t = 0$ is $-\mathrm{tr}(W(S)^\top Z)$. -/
theorem hasDerivAt_blockFiberObj_step {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsHermitian) (htr : Z.trace = 0) :
    HasDerivAt (fun t ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S Z hZ htr t))
      (-((blockWhitenedResidual M ρ hρ R₀ S)ᵀ * Z).trace) 0 := by
  let Zamb : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fromBlocks 0 0 0 Z
  have hZamb : Zamb.IsHermitian := Matrix.IsHermitian.fromBlocks isHermitian_zero (by simp) hZ
  rw [show (fun t ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S Z hZ htr t)) =
      halfDistSqCurve R₀ (blockDiagSPD M ρ hρ S) Zamb hZamb by
    funext t; rw [blockFiberObj_apply, blockDiagSPD_detOneGeodesicStep, halfDistSqCurve_apply]]
  refine (hasDerivAt_halfDistSqCurve_zero R₀ (blockDiagSPD M ρ hρ S) Zamb hZamb).congr_deriv ?_
  let Q := blockDiagSPD M ρ hρ S
  let R := cfc Real.log (Q.invSqrt.val * R₀.val * Q.invSqrt.val)
  have htr_amb : (Rᵀ * Zamb).trace = ((R.toBlocks₂₂)ᵀ * Z).trace := by
    conv_lhs => rw [← fromBlocks_toBlocks R, fromBlocks_transpose]
    dsimp only [Zamb]; rw [fromBlocks_multiply]; simp [Matrix.trace, Fintype.sum_sum_type]
  rw [show ((cfc Real.log (Q.invSqrt.val * R₀.val * Q.invSqrt.val))ᵀ * Zamb).trace =
      (Rᵀ * Zamb).trace from rfl, htr_amb, blockWhitenedResidual_def]
  dsimp only
  rw [transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, htr, smul_zero, sub_zero]

/-- **Two-sided second-derivative bounds along any trace-free geodesic step on `DetOneSPD n`.** -/
theorem deriv2_blockFiberObj_step_bounds {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ)
    (hρ : 0 < ρ) (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n)
    (Z : Matrix (Fin n) (Fin n) ℝ) (hZ : Z.IsHermitian) (htr : Z.trace = 0) (t : ℝ) :
    frobNorm Z ^ 2 ≤
        deriv (deriv (fun s ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S Z hZ htr s))) t ∧
      deriv (deriv (fun s ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S Z hZ htr s))) t ≤
        psiMajorant
          (dist R₀ (blockDiagSPD M ρ hρ (detOneGeodesicStep S Z hZ htr t)) / Real.sqrt 2) *
          frobNorm Z ^ 2 := by
  let Zamb : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fromBlocks 0 0 0 Z
  have hZamb : Zamb.IsHermitian := Matrix.IsHermitian.fromBlocks isHermitian_zero (by simp) hZ
  rw [show (fun s ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S Z hZ htr s)) =
      halfDistSqCurve R₀ (blockDiagSPD M ρ hρ S) Zamb hZamb by
    funext s; rw [blockFiberObj_apply, blockDiagSPD_detOneGeodesicStep, halfDistSqCurve_apply],
    blockDiagSPD_detOneGeodesicStep]
  simpa [Zamb, frobNorm_fromBlocks_zero] using
    deriv2_halfDistSqCurve_bounds R₀ (blockDiagSPD M ρ hρ S) Zamb hZamb t

private lemma trace_cfc_log_detOne_whitened {n : ℕ} (S₁ S₂ : DetOneSPD n) :
    (cfc Real.log (S₁.toPosDef.invSqrt.val * S₂.toPosDef.val * S₁.toPosDef.invSqrt.val)).trace =
      0 :=
  Real.exp_injective <| by
    have hpos := posDef_symm_conj_isUnit S₁.toPosDef.invSqrt.prop.1
      S₁.toPosDef.invSqrt.prop.isUnit S₂.toPosDef.prop
    have hnh_det : S₁.toPosDef.invSqrt.val.det = 1 := by
      rw [PosDefMatrix.coe_invSqrt, S₁.toPosDef.prop.posSemidef.det_rpow]; simp [S₁.det_eq_one]
    rw [← det_exp_of_isHermitian (isHermitian_cfc_log _), hpos.exp_cfc_log, Matrix.det_mul,
      Matrix.det_mul, hnh_det, S₂.det_eq_one, one_mul, mul_one, Real.exp_zero]

/-- The block-diagonal embedding commutes with `DetOneSPD.geodesic` and `PosDefMatrix.geodesic`. -/
theorem blockDiagSPD_geodesic {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (S₁ S₂ : DetOneSPD n) (t : ℝ) :
    blockDiagSPD M ρ hρ (DetOneSPD.geodesic S₁ S₂ t) =
      PosDefMatrix.geodesic (blockDiagSPD M ρ hρ S₁) (blockDiagSPD M ρ hρ S₂) t := by
  let H := cfc Real.log (S₁.toPosDef.invSqrt.val * S₂.toPosDef.val * S₁.toPosDef.invSqrt.val)
  have hgeo_step : DetOneSPD.geodesic S₁ S₂ t =
      detOneGeodesicStep S₁ H (isHermitian_cfc_log _) (trace_cfc_log_detOne_whitened S₁ S₂) t := by
    apply DetOneSPD.ext; ext : 1
    rw [DetOneSPD.coe_geodesic, PosDefMatrix.coe_geodesic, coe_detOneGeodesicStep,
      PosDefMatrix.coe_sqrt, ← PosDefMatrix.coe_invSqrt S₁.toPosDef]
  rw [hgeo_step, blockDiagSPD_detOneGeodesicStep]; ext : 1
  rw [coe_spdGeodesicCurve, PosDefMatrix.coe_geodesic, PosDefMatrix.coe_sqrt,
    cfc_log_blockDiagSPD_whitened M ρ hρ S₁ S₂, ← PosDefMatrix.coe_invSqrt S₁.toPosDef]

private lemma blockFiberObj_first_order_strong_convex {m n : ℕ} (M : PosDefMatrix (Fin m))
    (ρ : ℝ) (hρ : 0 < ρ) (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S₁ S₂ : DetOneSPD n) :
    let H := cfc Real.log (S₁.toPosDef.invSqrt.val * S₂.toPosDef.val * S₁.toPosDef.invSqrt.val)
    frobNorm H = dist S₁ S₂ ∧
      -((blockWhitenedResidual M ρ hρ R₀ S₁)ᵀ * H).trace + (1 / 2 : ℝ) * dist S₁ S₂ ^ 2 ≤
        blockFiberObj M ρ hρ R₀ S₂ - blockFiberObj M ρ hρ R₀ S₁ := by
  intro H
  have hH : H.IsHermitian := isHermitian_cfc_log _
  have htr : H.trace = 0 := trace_cfc_log_detOne_whitened S₁ S₂
  have hfrob : frobNorm H = dist S₁ S₂ := by
    rw [DetOneSPD.dist_def, PosDefMatrix.dist_def, ← PosDefMatrix.coe_invSqrt]
  have hstep1 : detOneGeodesicStep S₁ H hH htr 1 = S₂ := by
    apply DetOneSPD.ext; ext : 1
    have hgeo1 := congrArg PosDefMatrix.val (PosDefMatrix.geodesic_one S₁.toPosDef S₂.toPosDef)
    rw [PosDefMatrix.coe_geodesic, one_smul, ← PosDefMatrix.coe_sqrt,
      ← PosDefMatrix.coe_invSqrt] at hgeo1
    rw [coe_detOneGeodesicStep, one_smul]; exact hgeo1
  let φ : ℝ → ℝ := fun t ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S₁ H hH htr t)
  have hφ_c2 : ContDiff ℝ 2 φ :=
    (contDiff_blockFiberObj_step M ρ hρ R₀ S₁ H hH htr).of_le (by simp)
  have hφ1 : ContDiff ℝ 1 (deriv φ) :=
    (by simpa only [one_add_one_eq_two] using hφ_c2 : ContDiff ℝ (1 + 1) φ).deriv'
  have hd0 := hasDerivAt_blockFiberObj_step M ρ hρ R₀ S₁ H hH htr
  have hd1_ge (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      deriv φ 0 + dist S₁ S₂ ^ 2 * s ≤ deriv φ s := by
    have hint : (∫ _ in (0 : ℝ)..s, dist S₁ S₂ ^ 2) ≤ ∫ u in (0 : ℝ)..s, deriv (deriv φ) u := by
      refine intervalIntegral.integral_mono_on hs.1
        (continuous_const.intervalIntegrable 0 s)
        (hφ1.continuous_deriv_one.intervalIntegrable 0 s) fun u _ ↦ ?_
      rw [← hfrob]; exact (deriv2_blockFiberObj_step_bounds M ρ hρ R₀ S₁ H hH htr u).1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hφ_c2.differentiable_deriv_two u).hasDerivAt)
        (hφ1.continuous_deriv_one.intervalIntegrable 0 s)] at hint
    linarith
  have hint2 : (∫ s in (0 : ℝ)..1, (deriv φ 0 + dist S₁ S₂ ^ 2 * s)) ≤
      ∫ s in (0 : ℝ)..1, deriv φ s :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (hφ1.continuous.intervalIntegrable 0 1) hd1_ge
  have hquad : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ deriv φ 0 * u + (1 / 2 : ℝ) * dist S₁ S₂ ^ 2 * u ^ 2)
        (deriv φ 0 + dist S₁ S₂ ^ 2 * s) s := fun s _ ↦
    (((hasDerivAt_id s).const_mul (deriv φ 0)).add
      ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * dist S₁ S₂ ^ 2))).congr_deriv
      (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hquad
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hφ_c2.differentiable two_ne_zero s).hasDerivAt)
      (hφ1.continuous.intervalIntegrable 0 1)] at hint2
  have hφ0 : φ 0 = blockFiberObj M ρ hρ R₀ S₁ := by simp [φ]
  have hφ_one : φ 1 = blockFiberObj M ρ hρ R₀ S₂ := by dsimp only [φ]; rw [hstep1]
  rw [hφ0, hφ_one, hd0.deriv] at hint2
  exact ⟨hfrob, by linarith⟩

/-- **Existence and uniqueness of the block-diagonal fiber minimizer.** For any
$M \in \mathrm{SPD}^m$, $\rho > 0$, and $R_0 \in \mathrm{SPD}^{m+n}$, `blockFiberObj M ρ hρ R₀`
attains a unique global minimum on `DetOneSPD n`. -/
theorem existsUnique_min_blockFiberObj {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) :
    ∃! S_star : DetOneSPD n, ∀ S : DetOneSPD n,
      blockFiberObj M ρ hρ R₀ S_star ≤ blockFiberObj M ρ hρ R₀ S := by
  let _ : TauCeti.IsCATZeroSpace (PosDefMatrix (Fin m ⊕ Fin n)) :=
    Papers.arxiv_2607_06723.instIsCATZeroSpacePosDefMatrix
  let emb : DetOneSPD n → PosDefMatrix (Fin m ⊕ Fin n) := blockDiagSPD M ρ hρ
  have hisom : Isometry emb := isometry_iff_dist_eq.mpr (dist_blockDiagSPD M ρ hρ)
  let C : Set (PosDefMatrix (Fin m ⊕ Fin n)) := Set.range emb
  have hC_ne : C.Nonempty := ⟨emb 1, 1, rfl⟩
  have hC_comp : IsComplete C := hisom.isUniformInducing.isComplete_range
  have hC_conv : Metric.IsGeodesicallyConvex C := by
    rw [Metric.isGeodesicallyConvex_def]
    rintro γ x y hγ ⟨S₁, rfl⟩ ⟨S₂, rfl⟩ t ht
    refine ⟨DetOneSPD.geodesic S₁ S₂ t, ?_⟩
    rw [hγ.eqOn (isGeodesicSegment_posDefGeodesic (emb S₁) (emb S₂)) ht]
    exact blockDiagSPD_geodesic M ρ hρ S₁ S₂ t
  obtain ⟨Q_star, ⟨⟨S_star, rfl⟩, hQ_min⟩, hQ_uniq⟩ :=
    Metric.existsUnique_catZeroProj hC_ne hC_comp hC_conv R₀
  have hhalf_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (1 / 2 : ℝ) * a ^ 2 ≤ (1 / 2 : ℝ) * b ^ 2 ↔ a ≤ b :=
    ⟨fun h ↦ by nlinarith,
      fun h ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) (by norm_num)⟩
  refine ⟨S_star, fun S ↦ ?_, fun S' hS' ↦ ?_⟩
  · rw [blockFiberObj_apply, blockFiberObj_apply, hhalf_le dist_nonneg dist_nonneg]
    exact hQ_min (emb S) ⟨S, rfl⟩
  · apply hisom.injective
    refine hQ_uniq (emb S') ⟨⟨S', rfl⟩, ?_⟩
    rintro _ ⟨S, rfl⟩; exact (hhalf_le dist_nonneg dist_nonneg).mp (hS' S)

/-- The unique global minimizer $S_\star \in \mathscr{P}_n$ of `blockFiberObj M ρ hρ R₀`. -/
def blockFiberMinimizer {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) : DetOneSPD n :=
  (existsUnique_min_blockFiberObj M ρ hρ R₀).choose

/-- Definitional equality for `blockFiberMinimizer`. -/
theorem blockFiberMinimizer_def {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) :
    blockFiberMinimizer M ρ hρ R₀ = (existsUnique_min_blockFiberObj M ρ hρ R₀).choose := by rfl

/-- `blockFiberMinimizer M ρ hρ R₀` minimizes `blockFiberObj M ρ hρ R₀` over all `DetOneSPD n`. -/
theorem blockFiberObj_minimizer_le {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    blockFiberObj M ρ hρ R₀ (blockFiberMinimizer M ρ hρ R₀) ≤ blockFiberObj M ρ hρ R₀ S :=
  (existsUnique_min_blockFiberObj M ρ hρ R₀).choose_spec.1 S

/-- Characterization of `blockFiberMinimizer` by optimality. -/
theorem eq_blockFiberMinimizer_iff {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    S = blockFiberMinimizer M ρ hρ R₀ ↔
      ∀ S' : DetOneSPD n, blockFiberObj M ρ hρ R₀ S ≤ blockFiberObj M ρ hρ R₀ S' :=
  ⟨fun h ↦ h ▸ blockFiberObj_minimizer_le M ρ hρ R₀,
    fun h ↦ (existsUnique_min_blockFiberObj M ρ hρ R₀).choose_spec.2 S h⟩

/-- **Exact normal equation for the block-diagonal fiber minimizer.** A point
$S \in \mathscr{P}_n$ minimizes `blockFiberObj M ρ hρ R₀` if and only if its trace-free whitened
residual `blockWhitenedResidual M ρ hρ R₀ S` vanishes. -/
theorem blockWhitenedResidual_eq_zero_iff {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ)
    (hρ : 0 < ρ) (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    blockWhitenedResidual M ρ hρ R₀ S = 0 ↔ S = blockFiberMinimizer M ρ hρ R₀ := by
  rw [eq_blockFiberMinimizer_iff]
  constructor
  · intro h0 S'
    have hsc := (blockFiberObj_first_order_strong_convex M ρ hρ R₀ S S').2
    rw [h0, transpose_zero, Matrix.zero_mul, Matrix.trace_zero, neg_zero, zero_add] at hsc
    linarith [sq_nonneg (dist S S')]
  · intro hmin
    let W := blockWhitenedResidual M ρ hρ R₀ S
    have hW_herm := isHermitian_blockWhitenedResidual M ρ hρ R₀ S
    have hW_tr := trace_blockWhitenedResidual M ρ hρ R₀ S
    let φ : ℝ → ℝ := fun t ↦ blockFiberObj M ρ hρ R₀ (detOneGeodesicStep S W hW_herm hW_tr t)
    have hloc : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t ↦ by
      dsimp only [φ]; rw [detOneGeodesicStep_zero]; exact hmin _
    have hd0 := hasDerivAt_blockFiberObj_step M ρ hρ R₀ S W hW_herm hW_tr
    have hderiv0 : deriv φ 0 = 0 := hloc.deriv_eq_zero
    rw [hd0.deriv, ← PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
      ← PosDefMatrix.frobNorm_sq] at hderiv0
    exact eq_zero_of_frobNorm_eq_zero (sq_eq_zero_iff.mp (neg_eq_zero.mp hderiv0))

@[simp]
theorem blockWhitenedResidual_minimizer {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ)
    (hρ : 0 < ρ) (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) :
    blockWhitenedResidual M ρ hρ R₀ (blockFiberMinimizer M ρ hρ R₀) = 0 :=
  (blockWhitenedResidual_eq_zero_iff M ρ hρ R₀ _).mpr rfl

/-- **Quadratic growth bound** $\frac{1}{2} d_{\mathrm{AI}}(S, S_\star)^2 \le
f(S) - f(S_\star)$ around `blockFiberMinimizer`. -/
theorem half_dist_sq_le_blockFiberObj_sub_min {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ)
    (hρ : 0 < ρ) (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    (1 / 2 : ℝ) * dist S (blockFiberMinimizer M ρ hρ R₀) ^ 2 ≤
      blockFiberObj M ρ hρ R₀ S - blockFiberObj M ρ hρ R₀ (blockFiberMinimizer M ρ hρ R₀) := by
  let S_star := blockFiberMinimizer M ρ hρ R₀
  have hsc := (blockFiberObj_first_order_strong_convex M ρ hρ R₀ S_star S).2
  rw [blockWhitenedResidual_minimizer, transpose_zero, Matrix.zero_mul, Matrix.trace_zero,
    neg_zero, zero_add, dist_comm] at hsc
  exact hsc

/-- **Sharp posterior distance certificate.** For every $S \in \mathscr{P}_n$,
$d_{\mathrm{AI}}(S, S_\star) \le \|W(S)\|_F$. -/
theorem dist_le_frobNorm_blockWhitenedResidual {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ)
    (hρ : 0 < ρ) (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    dist S (blockFiberMinimizer M ρ hρ R₀) ≤ frobNorm (blockWhitenedResidual M ρ hρ R₀ S) := by
  let S_star := blockFiberMinimizer M ρ hρ R₀
  let W := blockWhitenedResidual M ρ hρ R₀ S
  let H := cfc Real.log (S.toPosDef.invSqrt.val * S_star.toPosDef.val * S.toPosDef.invSqrt.val)
  let D : ℝ := dist S S_star
  obtain ⟨hH_frob, hsc⟩ := blockFiberObj_first_order_strong_convex M ρ hρ R₀ S S_star
  have hqg := half_dist_sq_le_blockFiberObj_sub_min M ρ hρ R₀ S
  have hcs : (Wᵀ * H).trace ≤ frobNorm W * frobNorm H :=
    (le_abs_self _).trans (abs_trace_transpose_mul_le W H)
  rw [hH_frob] at hcs
  have hD_sq : D ^ 2 ≤ frobNorm W * D := by dsimp only [D]; linarith
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist S S_star) with h0 | hpos
  · rw [← h0]; exact PosDefMatrix.frobNorm_nonneg W
  · exact le_of_mul_le_mul_right (by simpa only [D, sq] using hD_sq) hpos

/-- **Sharp posterior optimality-gap certificate.** For every $S \in \mathscr{P}_n$,
$0 \le f(S) - f(S_\star) \le \frac{1}{2} \|W(S)\|_F^2$. -/
theorem blockFiberObj_sub_min_bounds {m n : ℕ} (M : PosDefMatrix (Fin m)) (ρ : ℝ) (hρ : 0 < ρ)
    (R₀ : PosDefMatrix (Fin m ⊕ Fin n)) (S : DetOneSPD n) :
    0 ≤ blockFiberObj M ρ hρ R₀ S - blockFiberObj M ρ hρ R₀ (blockFiberMinimizer M ρ hρ R₀) ∧
      blockFiberObj M ρ hρ R₀ S - blockFiberObj M ρ hρ R₀ (blockFiberMinimizer M ρ hρ R₀) ≤
        (1 / 2 : ℝ) * frobNorm (blockWhitenedResidual M ρ hρ R₀ S) ^ 2 := by
  let S_star := blockFiberMinimizer M ρ hρ R₀
  let W := blockWhitenedResidual M ρ hρ R₀ S
  let H := cfc Real.log (S.toPosDef.invSqrt.val * S_star.toPosDef.val * S.toPosDef.invSqrt.val)
  let D : ℝ := dist S S_star
  obtain ⟨hH_frob, hsc⟩ := blockFiberObj_first_order_strong_convex M ρ hρ R₀ S S_star
  have hcs : (Wᵀ * H).trace ≤ frobNorm W * frobNorm H :=
    (le_abs_self _).trans (abs_trace_transpose_mul_le W H)
  rw [hH_frob] at hcs
  refine ⟨sub_nonneg.mpr (blockFiberObj_minimizer_le M ρ hρ R₀ S), ?_⟩
  have hgap : blockFiberObj M ρ hρ R₀ S - blockFiberObj M ρ hρ R₀ S_star ≤
      frobNorm W * D - (1 / 2 : ℝ) * D ^ 2 := by dsimp only [D]; linarith
  nlinarith [sq_nonneg (D - frobNorm W)]

end BlockFiberCalculus

end Papers.arxiv_2607_06723
