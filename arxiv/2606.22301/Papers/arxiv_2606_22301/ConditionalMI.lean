module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Siqi Na, "Differentiable
   Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks",
   arXiv:2606.22301 (v1), https://arxiv.org/abs/2606.22301v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.InformationTheory.Entropy.ComplexGaussianBlock
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2606_22301.ProbabilityModel
import PaperLib.InformationTheory.KullbackLeibler.BlockGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Closed-Form Conditional Mutual Information via Sub-Block Schur Complements

Formalization of Section III-A, Remark 3, Appendix B, and Appendix C (`d`-separation and
3-Schur identities) of Wadayama and Na (`arXiv:2606.22301v1`).

## Main declarations

- `logDetHPD`, `logDetHPD_eq_two_sum_log_choleskyLower`, `choleskySchurSolve`,
  `choleskySchurSolve_mul`, `schurComplement_eq_sub_conjTranspose_choleskySchurSolve`,
  `symmetrizeMat`, `jitterRegularize`, `stabilizedCondCov`,
  `stabilizedCondCov_posDef_of_posSemidef`.
- `LinearGaussianDAG.condCov`, `LinearGaussianDAG.condCrossCov`, `LinearGaussianDAG.condCov_posDef`,
  `LinearGaussianDAG.supportCov_posDef_of_blocks`, `LinearGaussianDAG.condMutualInfo`,
  `LinearGaussianDAG.stabilizedCondMutualInfo`, `LinearGaussianDAG.condDiffEntropy`,
  `LinearGaussianDAG.condDiffEntropy_eq_complexLebesgueDiffEntropy_mmseResidual`,
  `LinearGaussianDAG.condDiffEntropy_eq_multivariateDiffEntropy_mmseResidual`,
  `LinearGaussianDAG.condMutualInfo_eq_three_schur`, `LinearGaussianDAG.condMutualInfo_comm`,
  `LinearGaussianDAG.condMutualInfo_nonneg`,
  `LinearGaussianDAG.condMutualInfo_eq_zero_iff_condCrossCov_eq_zero`,
  `LinearGaussianDAG.condMutualInfoRV_blockVec_eq_ofReal_condMutualInfo`,
  `LinearGaussianDAG.toReal_condMutualInfoRV_blockVec_eq`,
  `LinearGaussianDAG.condIndepFun_blockVec_iff_condMutualInfo_eq_zero`,
  `LinearGaussianDAG.condIndepFun_blockVec_iff_condCrossCov_eq_zero`,
  `LinearGaussianDAG.condCov_reindex`, `LinearGaussianDAG.logDetHPD_condCov_reindex`,
  `LinearGaussianDAG.condDiffEntropy_reindex`, `LinearGaussianDAG.condMutualInfo_reindex`.

## Source correspondence

- Section III-A (`sec:logdet_mi`), equations `(6)`--`(8)`, Proposition 1 (`prop:cmi_schur`),
  Remark 3 (`rem:cholesky`), Appendix B (`app:entropy`, equations `(18)`--`(20)`), and
  Appendix C (`app:symbolic_dag`, equation `(21)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22301

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Matrix ComplexOrder

section BlockSchurAndCholesky

/-- Real log-determinant `log det Σ` of a Hermitian positive-definite complex matrix `Σ`. -/
noncomputable def logDetHPD {n : Type*} [Fintype n] [DecidableEq n] (S_mat : Matrix n n ℂ) : ℝ :=
  Real.log S_mat.det.re

theorem logDetHPD_def {n : Type*} [Fintype n] [DecidableEq n] (S_mat : Matrix n n ℂ) :
    logDetHPD S_mat = Real.log S_mat.det.re := (rfl)

/-- For any positive-definite complex matrix `Σ`, `(det Σ).re > 0`. -/
theorem re_det_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {S_mat : Matrix n n ℂ} (hS : S_mat.PosDef) : 0 < S_mat.det.re := hS.det_pos.1

/-- For any positive-definite complex matrix `Σ`, `((det Σ).re : ℂ) = det Σ`. -/
theorem ofReal_re_det_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {S_mat : Matrix n n ℂ} (hS : S_mat.PosDef) : ((S_mat.det.re : ℝ) : ℂ) = S_mat.det :=
  hS.isHermitian.ofReal_re_det

/-- Additivity `log det (A * B) = log det A + log det B` on positive-definite matrices. -/
theorem logDetHPD_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    logDetHPD (A * B) = logDetHPD A + logDetHPD B := by
  unfold logDetHPD
  rw [Matrix.det_mul, ← ofReal_re_det_of_posDef hA, ← ofReal_re_det_of_posDef hB,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact Real.log_mul (re_det_pos_of_posDef hA).ne' (re_det_pos_of_posDef hB).ne'

/-- Schur determinant factorization `det (fromBlocks A B Bᴴ D) = det D * det (A - B D⁻¹ Bᴴ)`. -/
theorem det_fromBlocks_posDef₂₂ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) {D : Matrix n n ℂ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).det = D.det * (Matrix.schurComplement A B D).det := by
  let _ : Invertible D := hD.isUnit.invertible
  rw [Matrix.det_fromBlocks₂₂ A B Bᴴ D, Matrix.invOf_eq_nonsing_inv, Matrix.schurComplement_def]

/-- Log-determinant Schur chain rule on HPD block matrices. -/
theorem logDetHPD_fromBlocks₂₂ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix m n ℂ} {D : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A B Bᴴ D).PosDef) :
    logDetHPD (Matrix.fromBlocks A B Bᴴ D) =
      logDetHPD D + logDetHPD (Matrix.schurComplement A B D) := by
  have hD : D.PosDef := by
    have heq : D = (Matrix.fromBlocks A B Bᴴ D).submatrix Sum.inr Sum.inr := by ext i j; rfl
    rw [heq]; exact hM.submatrix Sum.inr_injective
  have hS : (Matrix.schurComplement A B D).PosDef := Matrix.posDef_schurComplement_of_fromBlocks hM
  unfold logDetHPD
  rw [det_fromBlocks_posDef₂₂ A B hD, ← ofReal_re_det_of_posDef hD,
    ← ofReal_re_det_of_posDef hS, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact Real.log_mul (re_det_pos_of_posDef hD).ne' (re_det_pos_of_posDef hS).ne'

/-- Cholesky log-determinant identity `log det Σ = 2 ∑ i, log (L_{ii}.re)` for `Lᴴ L = Σ`
from `Matrix.PosSemidef.choleskyLower` (Remark 3 `rem:cholesky`). -/
theorem logDetHPD_eq_two_sum_log_choleskyLower {n : Type*} [Fintype n] [LinearOrder n]
    {S_mat : Matrix n n ℂ} (hS : S_mat.PosDef) :
    let L := hS.posSemidef.choleskyLower
    logDetHPD S_mat = 2 * ∑ i : n, Real.log (L i i).re := by
  intro L
  have hdiag_nonneg : ∀ i, 0 ≤ L i i := hS.posSemidef.choleskyLower_diag_nonneg
  have hdiag_real : ∀ i, ((L i i).re : ℂ) = L i i := fun i =>
    Complex.ext rfl (RCLike.nonneg_iff.mp (hdiag_nonneg i)).2.symm
  have hdet_sq : S_mat.det = ((∏ i : n, (L i i).re) ^ 2 : ℝ) := by
    rw [hS.posSemidef.det_eq_prod_choleskyLower_diag_sq]
    have hprod : ∏ i : n, L i i = ((∏ i : n, (L i i).re : ℝ) : ℂ) := by
      push_cast; exact Finset.prod_congr rfl fun i _ => (hdiag_real i).symm
    rw [hprod]; push_cast; ring
  have hre : S_mat.det.re = (∏ i : n, (L i i).re) ^ 2 := by rw [hdet_sq, Complex.ofReal_re]
  have hdiag_pos : ∀ i : n, 0 < (L i i).re := fun i => by
    refine lt_of_le_of_ne (RCLike.nonneg_iff.mp (hdiag_nonneg i)).1 fun h0 => ?_
    have hdet0 : S_mat.det.re = 0 := by
      rw [hre, Finset.prod_eq_zero (Finset.mem_univ i) h0.symm, sq, mul_zero]
    exact (re_det_pos_of_posDef hS).ne' hdet0
  unfold logDetHPD
  rw [hre, Real.log_pow, Nat.cast_ofNat, Real.log_prod fun i _ => (hdiag_pos i).ne']

/-- Forward triangular solve `Z = (Lᴴ)⁻¹ Bᴴ` for Cholesky factor `L` with `Lᴴ L = D`
(Remark 3 `rem:cholesky`). -/
noncomputable def choleskySchurSolve {m n : Type*} [Fintype n] [LinearOrder n]
    {D : Matrix n n ℂ} (hD : D.PosDef) (B : Matrix m n ℂ) : Matrix n m ℂ :=
  (hD.posSemidef.choleskyLowerᴴ)⁻¹ * Bᴴ

theorem choleskySchurSolve_def {m n : Type*} [Fintype n] [LinearOrder n]
    {D : Matrix n n ℂ} (hD : D.PosDef) (B : Matrix m n ℂ) :
    choleskySchurSolve hD B = (hD.posSemidef.choleskyLowerᴴ)⁻¹ * Bᴴ := (rfl)

/-- Cholesky Schur-complement identity `schurComplement A B D = A - Zᴴ * Z` where
`Z = choleskySchurSolve hD B` solves `Lᴴ Z = Bᴴ` (Remark 3 `rem:cholesky`). -/
theorem schurComplement_eq_sub_conjTranspose_choleskySchurSolve {m n : Type*}
    [Fintype n] [LinearOrder n] {A : Matrix m m ℂ} {B : Matrix m n ℂ} {D : Matrix n n ℂ}
    (hD : D.PosDef) :
    Matrix.schurComplement A B D =
      A - (choleskySchurSolve hD B)ᴴ * choleskySchurSolve hD B := by
  rw [Matrix.schurComplement_def, choleskySchurSolve_def]
  set L : Matrix n n ℂ := hD.posSemidef.choleskyLower
  have hgram : Lᴴ * L = D := hD.posSemidef.conjTranspose_choleskyLower_mul_self
  have hL_det_prod : (star L.det) * L.det = D.det := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hgram]
  have hL_det_ne : L.det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hL_det_prod; exact hD.det_pos.ne' hL_det_prod.symm
  have hLh_det_ne : Lᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hL_det_ne
  have hinv_rev : D⁻¹ = L⁻¹ * (Lᴴ)⁻¹ := by
    rw [← hgram]; refine Matrix.inv_eq_right_inv ?_
    calc (Lᴴ * L) * (L⁻¹ * (Lᴴ)⁻¹) = Lᴴ * (L * L⁻¹) * (Lᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Lᴴ * 1 * (Lᴴ)⁻¹ := by rw [Matrix.mul_nonsing_inv L (IsUnit.mk0 L.det hL_det_ne)]
      _ = Lᴴ * (Lᴴ)⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Lᴴ (IsUnit.mk0 Lᴴ.det hLh_det_ne)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose,
    hinv_rev]
  simp only [Matrix.mul_assoc]

/-- Forward triangular solve identity `Lᴴ Z = Bᴴ` for `Z = choleskySchurSolve hD B`
(Remark 3 `rem:cholesky`). -/
theorem choleskySchurSolve_mul {m n : Type*} [Fintype n] [LinearOrder n]
    {D : Matrix n n ℂ} (hD : D.PosDef) (B : Matrix m n ℂ) :
    (hD.posSemidef.choleskyLower)ᴴ * choleskySchurSolve hD B = Bᴴ := by
  rw [choleskySchurSolve_def]
  set L : Matrix n n ℂ := hD.posSemidef.choleskyLower
  have hgram : Lᴴ * L = D := hD.posSemidef.conjTranspose_choleskyLower_mul_self
  have hL_det_prod : (star L.det) * L.det = D.det := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hgram]
  have hL_det_ne : L.det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hL_det_prod; exact hD.det_pos.ne' hL_det_prod.symm
  have hLh_det_ne : Lᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hL_det_ne
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Lᴴ (IsUnit.mk0 Lᴴ.det hLh_det_ne),
    Matrix.one_mul]

/-- Symmetrization `(1/2) (Σ + Σᴴ)` of a complex square matrix (Remark 3 `rem:cholesky`). -/
noncomputable def symmetrizeMat {n : Type*} (S_mat : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1 / 2 : ℂ)) • (S_mat + S_matᴴ)

theorem symmetrizeMat_def {n : Type*} (S_mat : Matrix n n ℂ) :
    symmetrizeMat S_mat = ((1 / 2 : ℂ)) • (S_mat + S_matᴴ) := (rfl)

theorem symmetrizeMat_isHermitian {n : Type*} (S_mat : Matrix n n ℂ) :
    (symmetrizeMat S_mat).IsHermitian := by
  rw [Matrix.IsHermitian, symmetrizeMat, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  congr 1; norm_num

theorem symmetrizeMat_eq_of_isHermitian {n : Type*} {S_mat : Matrix n n ℂ}
    (hS : S_mat.IsHermitian) : symmetrizeMat S_mat = S_mat := by
  rw [symmetrizeMat, hS.eq, ← two_smul ℂ S_mat, smul_smul]; norm_num

/-- Diagonal jitter regularization `symmetrizeMat Σ + ε I` (Remark 3 `rem:cholesky`). -/
noncomputable def jitterRegularize {n : Type*} [DecidableEq n] (ε : ℝ) (S_mat : Matrix n n ℂ) :
    Matrix n n ℂ :=
  symmetrizeMat S_mat + (ε : ℂ) • (1 : Matrix n n ℂ)

theorem jitterRegularize_def {n : Type*} [DecidableEq n] (ε : ℝ) (S_mat : Matrix n n ℂ) :
    jitterRegularize ε S_mat = symmetrizeMat S_mat + (ε : ℂ) • (1 : Matrix n n ℂ) := (rfl)

theorem jitterRegularize_posDef_of_posSemidef {n : Type*} [DecidableEq n]
    {S_mat : Matrix n n ℂ} (hS : S_mat.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (jitterRegularize ε S_mat).PosDef := by
  rw [jitterRegularize, symmetrizeMat_eq_of_isHermitian hS.isHermitian, add_comm]
  exact (Matrix.PosDef.one.smul (by exact_mod_cast hε)).add_posSemidef hS

/-- Two-point regularized Schur complement (Remark 3 `rem:cholesky`). -/
noncomputable def stabilizedCondCov {m n : Type*} [DecidableEq m] [Fintype n] [DecidableEq n]
    (ε₁ ε₂ : ℝ) (S_AA : Matrix m m ℂ) (S_AX : Matrix m n ℂ) (S_XX : Matrix n n ℂ) :
    Matrix m m ℂ :=
  jitterRegularize ε₂ (Matrix.schurComplement S_AA S_AX (jitterRegularize ε₁ S_XX))

theorem stabilizedCondCov_def {m n : Type*} [DecidableEq m] [Fintype n] [DecidableEq n]
    (ε₁ ε₂ : ℝ) (S_AA : Matrix m m ℂ) (S_AX : Matrix m n ℂ) (S_XX : Matrix n n ℂ) :
    stabilizedCondCov ε₁ ε₂ S_AA S_AX S_XX =
      jitterRegularize ε₂ (Matrix.schurComplement S_AA S_AX (jitterRegularize ε₁ S_XX)) := (rfl)

/-- Two-point jitter (`ε₁ > 0`, `ε₂ > 0`) turns any positive-semidefinite joint covariance block
`fromBlocks S_AA S_AX S_AXᴴ S_XX` into a strictly positive-definite conditional covariance
(Remark 3 `rem:cholesky`). -/
theorem stabilizedCondCov_posDef_of_posSemidef {m n : Type*} [Finite m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {S_AA : Matrix m m ℂ} {S_AX : Matrix m n ℂ} {S_XX : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks S_AA S_AX S_AXᴴ S_XX).PosSemidef)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    (stabilizedCondCov ε₁ ε₂ S_AA S_AX S_XX).PosDef := by
  have := Fintype.ofFinite m
  have hXX_psd : S_XX.PosSemidef := by
    have heq : S_XX = (Matrix.fromBlocks S_AA S_AX S_AXᴴ S_XX).submatrix Sum.inr Sum.inr := by
      ext i j; rfl
    rw [heq]; exact hM.submatrix _
  have hXX_jit_pd := jitterRegularize_posDef_of_posSemidef hXX_psd hε₁
  have hbot_psd : (Matrix.fromBlocks (0 : Matrix m m ℂ) 0 0
      ((ε₁ : ℂ) • (1 : Matrix n n ℂ))).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    · have hdot : star x ⬝ᵥ (Matrix.fromBlocks (0 : Matrix m m ℂ) 0 0
          ((ε₁ : ℂ) • (1 : Matrix n n ℂ))) *ᵥ x =
          ∑ j : n, ((ε₁ * Complex.normSq (x (Sum.inr j)) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (star (x (Sum.inr j))) (ε₁ : ℂ), mul_assoc,
          mul_comm (star (x (Sum.inr j))) (x (Sum.inr j)), Complex.star_def,
          Complex.mul_conj, Complex.ofReal_mul]
      rw [hdot]
      exact Finset.sum_nonneg fun j _ => by
        exact_mod_cast mul_nonneg hε₁.le (Complex.normSq_nonneg _)
  have hM_jit_psd : (Matrix.fromBlocks S_AA S_AX S_AXᴴ (jitterRegularize ε₁ S_XX)).PosSemidef := by
    rw [show Matrix.fromBlocks S_AA S_AX S_AXᴴ (jitterRegularize ε₁ S_XX) =
        Matrix.fromBlocks S_AA S_AX S_AXᴴ S_XX +
          Matrix.fromBlocks 0 0 0 ((ε₁ : ℂ) • (1 : Matrix n n ℂ)) by
      rw [Matrix.fromBlocks_add, jitterRegularize,
        symmetrizeMat_eq_of_isHermitian hXX_psd.isHermitian]; simp]
    exact hM.add hbot_psd
  exact jitterRegularize_posDef_of_posSemidef
    (Matrix.posSemidef_schurComplement_of_fromBlocks hM_jit_psd hXX_jit_pd) hε₂

end BlockSchurAndCholesky

namespace LinearGaussianDAG

variable {M K : ℕ} {d : Fin M → ℕ}

/-- Conditional covariance `Σ_{A|X} = Σ_{A,A} - Σ_{A,X} Σ_{X,X}⁻¹ Σ_{X,A}` via
`Matrix.schurComplement` (equation `(7)` `eq:schur`, reducing to `Σ_{A,A}` when `X` is empty). -/
noncomputable def condCov (G : LinearGaussianDAG M K d) {α ξ : Type*} [Fintype ξ] [DecidableEq ξ]
    (eA : α → Fin M) (eX : ξ → Fin M) :
    Matrix (Σ a : α, Fin (d (eA a))) (Σ a : α, Fin (d (eA a))) ℂ :=
  Matrix.schurComplement (G.blockExtract eA eA) (G.blockExtract eA eX) (G.blockExtract eX eX)

theorem condCov_eq_schurComplement (G : LinearGaussianDAG M K d) {α ξ : Type*}
    [Fintype ξ] [DecidableEq ξ] (eA : α → Fin M) (eX : ξ → Fin M) :
    G.condCov eA eX = Matrix.schurComplement (G.blockExtract eA eA)
      (G.blockExtract eA eX) (G.blockExtract eX eX) := (rfl)

theorem condCov_def (G : LinearGaussianDAG M K d) {α ξ : Type*} [Fintype ξ] [DecidableEq ξ]
    (eA : α → Fin M) (eX : ξ → Fin M) :
    G.condCov eA eX = G.blockExtract eA eA -
      G.blockExtract eA eX * (G.blockExtract eX eX)⁻¹ * G.blockExtract eX eA := by
  rw [condCov, Matrix.schurComplement_def, G.blockExtract_conjTranspose eA eX]

/-- Conditional cross-covariance `Σ_{A,B|C} = Σ_{A,B} - Σ_{A,C} Σ_{C,C}⁻¹ Σ_{C,B}`
(Appendix C `app:symbolic_dag`). -/
noncomputable def condCrossCov (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype γ] [DecidableEq γ] (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) :
    Matrix (Σ a : α, Fin (d (eA a))) (Σ b : β, Fin (d (eB b))) ℂ :=
  G.blockExtract eA eB - G.blockExtract eA eC * (G.blockExtract eC eC)⁻¹ * G.blockExtract eC eB

theorem condCrossCov_def (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype γ] [DecidableEq γ] (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) :
    G.condCrossCov eA eB eC = G.blockExtract eA eB -
      G.blockExtract eA eC * (G.blockExtract eC eC)⁻¹ * G.blockExtract eC eB := (rfl)

theorem condCrossCov_conjTranspose (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype γ] [DecidableEq γ] (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) :
    (G.condCrossCov eA eB eC)ᴴ = G.condCrossCov eB eA eC := by
  have hCC : (G.blockExtract eC eC).IsHermitian := by
    rw [Matrix.IsHermitian, G.blockExtract_conjTranspose]
  rw [condCrossCov_def, condCrossCov_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hCC.eq,
    G.blockExtract_conjTranspose eA eB, G.blockExtract_conjTranspose eA eC,
    G.blockExtract_conjTranspose eC eB, Matrix.mul_assoc]

/-- Boundary case `C = ∅`: `Σ_{A|∅} = Σ_{A,A}` (Proposition 1 boundary convention). -/
theorem condCov_of_isEmpty (G : LinearGaussianDAG M K d) {α ξ : Type*}
    [Fintype ξ] [DecidableEq ξ] [IsEmpty ξ] (eA : α → Fin M) (eX : ξ → Fin M) :
    G.condCov eA eX = G.blockExtract eA eA := by
  ext u v; simp only [condCov_def, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_empty, sub_zero]

/-- Positive definiteness of `Σ_{A|X} ≻ 0` whenever `Σ_{A∪X, A∪X} ≻ 0` (Proposition 1(a)). -/
theorem condCov_posDef (G : LinearGaussianDAG M K d) {α ξ : Type*}
    [Finite α] [Fintype ξ] [DecidableEq ξ] {eA : α → Fin M} {eX : ξ → Fin M}
    (hAX : (G.blockExtract (Sum.elim eA eX) (Sum.elim eA eX)).PosDef) :
    (G.condCov eA eX).PosDef := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hblocks : (Matrix.fromBlocks (G.blockExtract eA eA) (G.blockExtract eA eX)
      (G.blockExtract eA eX)ᴴ (G.blockExtract eX eX)).PosDef := by
    rw [G.blockExtract_conjTranspose eA eX, ← G.blockExtract_sum_eq_fromBlocks eA eX]
    exact hAX.submatrix (sigmaSumEquiv eA eX).symm.injective
  rw [condCov]; exact Matrix.posDef_schurComplement_of_fromBlocks hblocks

/-- Closed-form conditional mutual information
`I(V_A; V_B | V_C) = log det Σ_{A|C} - log det Σ_{A|BC}` (Proposition 1(b), eq. `(8)`). -/
noncomputable def condMutualInfo (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) : ℝ :=
  logDetHPD (G.condCov eA eC) - logDetHPD (G.condCov eA (Sum.elim eB eC))

theorem condMutualInfo_def (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) :
    G.condMutualInfo eA eB eC =
      logDetHPD (G.condCov eA eC) - logDetHPD (G.condCov eA (Sum.elim eB eC)) := (rfl)

private theorem condCov_submatrix_right_eq {m ξ₁ ξ₂ : Type*}
    [Fintype ξ₁] [Fintype ξ₂] [DecidableEq ξ₁] [DecidableEq ξ₂]
    {S_AA : Matrix m m ℂ} {S_AX : Matrix m ξ₁ ℂ} {S_XX : Matrix ξ₁ ξ₁ ℂ}
    {S_AX' : Matrix m ξ₂ ℂ} {S_XX' : Matrix ξ₂ ξ₂ ℂ}
    (e : ξ₁ ≃ ξ₂) (hXX : S_XX = S_XX'.submatrix e e) (hAX : S_AX = S_AX'.submatrix id e) :
    Matrix.schurComplement S_AA S_AX S_XX = Matrix.schurComplement S_AA S_AX' S_XX' := by
  ext u v
  simp only [Matrix.schurComplement_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hXX, hAX, Matrix.inv_submatrix_equiv, Matrix.submatrix_apply, id_eq]
  congr 1
  refine (Equiv.sum_comp e fun k =>
    (∑ j, S_AX' u (e j) * S_XX'⁻¹ (e j) k) * star (S_AX' v k)).trans ?_
  congr 1 with k; congr 1; exact Equiv.sum_comp e fun j => S_AX' u j * S_XX'⁻¹ j k

/-- Unconditional specialization `C = Empty` of Proposition 1(b). -/
theorem condMutualInfo_empty (G : LinearGaussianDAG M K d) {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (eA : α → Fin M) (eB : β → Fin M) :
    G.condMutualInfo eA eB Empty.elim =
      logDetHPD (G.blockExtract eA eA) - logDetHPD (G.condCov eA eB) := by
  unfold condMutualInfo; rw [G.condCov_of_isEmpty]; congr 2
  let eIdx : (Σ u : β ⊕ Empty, Fin (d (Sum.elim eB Empty.elim u))) ≃
      (Σ b : β, Fin (d (eB b))) :=
    { toFun := fun | ⟨Sum.inl b, i⟩ => ⟨b, i⟩ | ⟨Sum.inr e, _⟩ => e.elim
      invFun := fun ⟨b, i⟩ => ⟨Sum.inl b, i⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr e, _⟩ => e.elim
      right_inv := fun _ => rfl }
  refine condCov_submatrix_right_eq eIdx ?_ ?_
  · ext ⟨b | e, i⟩ ⟨b' | e', j⟩
    · simp [Matrix.submatrix_apply, blockExtract_apply, eIdx]
    · exact e'.elim
    · exact e.elim
    · exact e.elim
  · ext ⟨a, i⟩ ⟨b' | e', j⟩
    · simp [Matrix.submatrix_apply, blockExtract_apply, eIdx]
    · exact e'.elim

/-- Sufficient condition (`sec03_cmi.tex:85-88`) for positive definiteness of any extracted
support covariance `Σ_{S,S}`: if `Σ_R ≻ 0`, every non-root noise covariance `Σ_j ≻ 0`, and
`eS : α → Fin M` is injective, then `(G.blockExtract eS eS).PosDef`. -/
theorem supportCov_posDef_of_blocks (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosDef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosDef)
    {α : Type*} {eS : α → Fin M} (heS : Function.Injective eS) :
    (G.blockExtract eS eS).PosDef :=
  G.supportCov_posDef (G.globalCov_posDef (G.globalNoiseCov_posDef_of_blocks hroot hnoise)) heS

/-- Two-point jitter-regularized conditional mutual information surrogate
`I_{ε₁,ε₂}(V_A; V_B | V_C)` evaluated across the full feasible parameter domain
(`sec03_cmi.tex:229-238`, Remark 3 `rem:cholesky`). -/
noncomputable def stabilizedCondMutualInfo (ε₁ ε₂ : ℝ) (G : LinearGaussianDAG M K d)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) : ℝ :=
  logDetHPD (stabilizedCondCov ε₁ ε₂
      (G.blockExtract eA eA) (G.blockExtract eA eC) (G.blockExtract eC eC)) -
    logDetHPD (stabilizedCondCov ε₁ ε₂
      (G.blockExtract eA eA) (G.blockExtract eA (Sum.elim eB eC))
      (G.blockExtract (Sum.elim eB eC) (Sum.elim eB eC)))

theorem stabilizedCondMutualInfo_def (ε₁ ε₂ : ℝ) (G : LinearGaussianDAG M K d)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) :
    G.stabilizedCondMutualInfo ε₁ ε₂ eA eB eC =
      logDetHPD (stabilizedCondCov ε₁ ε₂
          (G.blockExtract eA eA) (G.blockExtract eA eC) (G.blockExtract eC eC)) -
        logDetHPD (stabilizedCondCov ε₁ ε₂
          (G.blockExtract eA eA) (G.blockExtract eA (Sum.elim eB eC))
          (G.blockExtract (Sum.elim eB eC) (Sum.elim eB eC))) :=
  (rfl)

/-- Conditional differential entropy `h(V_A | V_C) = log det Σ_{A|C} + d_A log(π e)`
in nats (Appendix B, equation `(18)` `eq:cond_entropy`). -/
noncomputable def condDiffEntropy (G : LinearGaussianDAG M K d) {α γ : Type*}
    [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (eA : α → Fin M) (eC : γ → Fin M) : ℝ :=
  logDetHPD (G.condCov eA eC) +
    (Fintype.card (Σ a : α, Fin (d (eA a))) : ℝ) * Real.log (Real.pi * Real.exp 1)

theorem condDiffEntropy_def (G : LinearGaussianDAG M K d) {α γ : Type*}
    [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (eA : α → Fin M) (eC : γ → Fin M) :
    G.condDiffEntropy eA eC = logDetHPD (G.condCov eA eC) +
      (Fintype.card (Σ a : α, Fin (d (eA a))) : ℝ) * Real.log (Real.pi * Real.exp 1) := (rfl)

/-- Equivalence `h(V_A | V_C) = log det (π e Σ_{A|C})` whenever `Σ_{A|C} ≻ 0` (eq. `(18)`). -/
theorem condDiffEntropy_eq_logDet_pi_exp (G : LinearGaussianDAG M K d) {α γ : Type*}
    [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {eA : α → Fin M} {eC : γ → Fin M} (hAC : (G.condCov eA eC).PosDef) :
    G.condDiffEntropy eA eC = logDetHPD (((Real.pi * Real.exp 1 : ℝ) : ℂ) • G.condCov eA eC) := by
  unfold condDiffEntropy logDetHPD
  set c : ℝ := Real.pi * Real.exp 1
  have hc_pos : 0 < c := mul_pos Real.pi_pos (Real.exp_pos 1)
  have hdet_smul : (((c : ℂ) • G.condCov eA eC).det).re =
      c ^ Fintype.card (Σ a : α, Fin (d (eA a))) * (G.condCov eA eC).det.re := by
    rw [Matrix.det_smul, ← Complex.ofReal_pow, ← ofReal_re_det_of_posDef hAC,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  rw [hdet_smul, Real.log_mul (pow_pos hc_pos _).ne' (re_det_pos_of_posDef hAC).ne',
    Real.log_pow, add_comm]

/-- Conditional entropy chain rule `I(V_A; V_B | V_C) = h(V_A | V_C) - h(V_A | V_{BC})`
(Appendix B, equation `(20)`). -/
theorem condMutualInfo_eq_condDiffEntropy_sub (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) :
    G.condMutualInfo eA eB eC =
      G.condDiffEntropy eA eC - G.condDiffEntropy eA (Sum.elim eB eC) := by
  unfold condMutualInfo condDiffEntropy; ring

/-- Bridge from `condDiffEntropy eA eC` to `InformationTheory.complexLebesgueDiffEntropy` of the
MMSE residual law `(G.dagMeasure.map (G.mmseResidual eA eC))` (Appendix B). -/
theorem condDiffEntropy_eq_complexLebesgueDiffEntropy_mmseResidual (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {eA : α → Fin M} {eC : γ → Fin M}
    (hAC : (G.blockExtract (Sum.elim eA eC) (Sum.elim eA eC)).PosDef) :
    ((G.condDiffEntropy eA eC : ℝ) : EReal) =
      PaperLib.InformationTheory.complexLebesgueDiffEntropy
        (G.dagMeasure.map (G.mmseResidual eA eC)) := by
  have hlaw := G.hasLaw_mmseResidual hroot hnoise hAC
  have hcond_pd : (G.condCov eA eC).PosDef := G.condCov_posDef hAC
  rw [condCov] at hcond_pd
  rw [hlaw.map_eq,
    PaperLib.InformationTheory.complexLebesgueDiffEntropy_properComplexGaussianMeasure 0 hcond_pd,
    condDiffEntropy_def, logDetHPD_def, condCov, add_comm]

/-- Bridge from `condDiffEntropy eA eC` to `InformationTheory.multivariateDiffEntropy` of the
realified MMSE residual under `TauCeti.complexToRealEuclidean` (Appendix B). -/
theorem condDiffEntropy_eq_multivariateDiffEntropy_mmseResidual (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {eA : α → Fin M} {eC : γ → Fin M}
    (hAC : (G.blockExtract (Sum.elim eA eC) (Sum.elim eA eC)).PosDef) :
    ((G.condDiffEntropy eA eC : ℝ) : EReal) =
      InformationTheory.multivariateDiffEntropy
        (G.dagMeasure.map fun ω =>
          TauCeti.complexToRealEuclidean _ (G.mmseResidual eA eC ω)) := by
  have hmeas_res : Measurable (G.mmseResidual eA eC) := by
    have h1 := G.measurable_blockVec eA
    have h2 := G.measurable_blockVec eC
    rw [LinearGaussianDAG.mmseResidual_def]
    refine measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp h1).sub ?_
    change Measurable fun ω =>
      ∑ j, (G.blockExtract eA eC * (G.blockExtract eC eC)⁻¹) i j * G.blockVec eC ω j
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul ((measurable_pi_apply j).comp h2)
  have hmap :
      (G.dagMeasure.map (G.mmseResidual eA eC)).map (TauCeti.complexToRealEuclidean _) =
        G.dagMeasure.map fun ω => TauCeti.complexToRealEuclidean _ (G.mmseResidual eA eC ω) :=
    Measure.map_map (TauCeti.complexToRealEuclidean _).continuous.measurable hmeas_res
  have : IsProbabilityMeasure (G.dagMeasure.map (G.mmseResidual eA eC)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_res.aemeasurable).mpr inferInstance
  rw [G.condDiffEntropy_eq_complexLebesgueDiffEntropy_mmseResidual hroot hnoise hAC,
    PaperLib.InformationTheory.complexLebesgueDiffEntropy_eq_multivariateDiffEntropy_map, hmap]

/-- Log-determinant identity `log det Σ_{A∪X, A∪X} = log det Σ_{X,X} + log det Σ_{A|X}`. -/
theorem logDetHPD_union_eq_add_condCov (G : LinearGaussianDAG M K d) {α ξ : Type*}
    [Fintype α] [Fintype ξ] [DecidableEq α] [DecidableEq ξ]
    {eA : α → Fin M} {eX : ξ → Fin M}
    (hAX : (G.blockExtract (Sum.elim eA eX) (Sum.elim eA eX)).PosDef) :
    logDetHPD (G.blockExtract (Sum.elim eA eX) (Sum.elim eA eX)) =
      logDetHPD (G.blockExtract eX eX) + logDetHPD (G.condCov eA eX) := by
  have hblocks : (Matrix.fromBlocks (G.blockExtract eA eA) (G.blockExtract eA eX)
      (G.blockExtract eA eX)ᴴ (G.blockExtract eX eX)).PosDef := by
    rw [G.blockExtract_conjTranspose eA eX, ← G.blockExtract_sum_eq_fromBlocks eA eX]
    exact hAX.submatrix (sigmaSumEquiv eA eX).symm.injective
  have hperm : logDetHPD (G.blockExtract (Sum.elim eA eX) (Sum.elim eA eX)) =
      logDetHPD (Matrix.fromBlocks (G.blockExtract eA eA) (G.blockExtract eA eX)
        (G.blockExtract eA eX)ᴴ (G.blockExtract eX eX)) := by
    unfold logDetHPD
    rw [G.blockExtract_conjTranspose eA eX, ← G.blockExtract_sum_eq_fromBlocks eA eX,
      Matrix.det_submatrix_equiv_self]
  rw [hperm, logDetHPD_fromBlocks₂₂ hblocks, condCov]

private theorem logDetHPD_blockExtract_reindex (G : LinearGaussianDAG M K d) {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : κ → Fin M) (σ : ι ≃ κ) :
    logDetHPD (G.blockExtract (e ∘ σ) (e ∘ σ)) = logDetHPD (G.blockExtract e e) := by
  unfold logDetHPD; rw [G.det_blockExtract_reindex e σ]

private theorem blockExtract_sumAssoc_posDef (G : LinearGaussianDAG M K d) {α β γ : Type*}
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    (G.blockExtract (Sum.elim (Sum.elim eA eB) eC)
      (Sum.elim (Sum.elim eA eB) eC)).PosDef := by
  let σAssoc := Equiv.sumAssoc α β γ
  have h_elim_comp :
      Sum.elim eA (Sum.elim eB eC) ∘ σAssoc = Sum.elim (Sum.elim eA eB) eC := by
    ext ((a | b) | c) <;> rfl
  rw [← h_elim_comp]
  let eIdx :
      (Σ u : (α ⊕ β) ⊕ γ, Fin (d (Sum.elim eA (Sum.elim eB eC) (σAssoc u)))) ≃
        (Σ v : α ⊕ (β ⊕ γ), Fin (d (Sum.elim eA (Sum.elim eB eC) v))) :=
    Equiv.sigmaCongr σAssoc (fun _ => Equiv.refl _)
  rw [show G.blockExtract (Sum.elim eA (Sum.elim eB eC) ∘ σAssoc)
      (Sum.elim eA (Sum.elim eB eC) ∘ σAssoc) =
    (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
      (Sum.elim eA (Sum.elim eB eC))).submatrix eIdx eIdx by
    ext ⟨u1, u2⟩ ⟨v1, v2⟩
    rw [Matrix.submatrix_apply, blockExtract_apply, blockExtract_apply]
    rfl]
  exact hABC.submatrix eIdx.injective

private theorem blockExtract_bc_posDef (G : LinearGaussianDAG M K d) {α β γ : Type*}
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    (G.blockExtract (Sum.elim eB eC) (Sum.elim eB eC)).PosDef := by
  let eIdx : (Σ u : β ⊕ γ, Fin (d (Sum.elim eB eC u))) →
      (Σ v : α ⊕ (β ⊕ γ), Fin (d (Sum.elim eA (Sum.elim eB eC) v))) :=
    fun u => ⟨Sum.inr u.1, u.2⟩
  rw [show G.blockExtract (Sum.elim eB eC) (Sum.elim eB eC) =
    (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
      (Sum.elim eA (Sum.elim eB eC))).submatrix eIdx eIdx by
    ext u v; simp [Matrix.submatrix_apply, blockExtract_apply, eIdx]]
  refine hABC.submatrix fun u v huv => ?_
  cases u; cases v; have h1 := Sum.inr.inj (congrArg Sigma.fst huv); subst h1; cases huv; rfl

private theorem blockExtract_ac_posDef (G : LinearGaussianDAG M K d) {α β γ : Type*}
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    (G.blockExtract (Sum.elim eA eC) (Sum.elim eA eC)).PosDef := by
  let eIdx : (Σ u : α ⊕ γ, Fin (d (Sum.elim eA eC u))) →
      (Σ v : α ⊕ (β ⊕ γ), Fin (d (Sum.elim eA (Sum.elim eB eC) v))) := fun
    | ⟨Sum.inl a, i⟩ => ⟨Sum.inl a, i⟩
    | ⟨Sum.inr c, i⟩ => ⟨Sum.inr (Sum.inr c), i⟩
  rw [show G.blockExtract (Sum.elim eA eC) (Sum.elim eA eC) =
    (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
      (Sum.elim eA (Sum.elim eB eC))).submatrix eIdx eIdx by
    ext ⟨a | c, i⟩ ⟨a' | c', j⟩ <;> simp [blockExtract_apply, eIdx]]
  refine hABC.submatrix fun u v huv => ?_
  rcases u with ⟨a | c, i⟩ <;> rcases v with ⟨a' | c', j⟩ <;> dsimp [eIdx] at huv
  · cases huv; rfl
  · cases huv
  · cases huv
  · cases huv; rfl

/-- Schur determinant factorization `log det Σ_{AB|C} = log det Σ_{B|C} + log det Σ_{A|BC}`. -/
theorem logDetHPD_condCov_sum_eq (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    logDetHPD (G.condCov (Sum.elim eA eB) eC) =
      logDetHPD (G.condCov eB eC) + logDetHPD (G.condCov eA (Sum.elim eB eC)) := by
  have h1 := G.logDetHPD_union_eq_add_condCov hABC
  have h2 := G.logDetHPD_union_eq_add_condCov (G.blockExtract_bc_posDef hABC)
  have h3 := G.logDetHPD_union_eq_add_condCov (G.blockExtract_sumAssoc_posDef hABC)
  have h_eq13 :
      logDetHPD (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
        (Sum.elim eA (Sum.elim eB eC))) =
      logDetHPD (G.blockExtract (Sum.elim (Sum.elim eA eB) eC)
        (Sum.elim (Sum.elim eA eB) eC)) := by
    rw [show Sum.elim (Sum.elim eA eB) eC = Sum.elim eA (Sum.elim eB eC) ∘ Equiv.sumAssoc α β γ by
      ext ((a | b) | c) <;> rfl, G.logDetHPD_blockExtract_reindex]
  linarith

/-- Symmetric 3-Schur formula of Appendix C (`eq:cmi_symmetric`):
`I(V_A; V_B | V_C) = log det Σ_{A|C} + log det Σ_{B|C} - log det Σ_{AB|C}`. -/
theorem condMutualInfo_eq_three_schur (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    G.condMutualInfo eA eB eC =
      logDetHPD (G.condCov eA eC) + logDetHPD (G.condCov eB eC) -
        logDetHPD (G.condCov (Sum.elim eA eB) eC) := by
  unfold condMutualInfo; rw [G.logDetHPD_condCov_sum_eq hABC]; ring

/-- `A ↔ B` symmetry of conditional mutual information (`sec03_cmi.tex`, lines 171--176). -/
theorem condMutualInfo_comm (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    G.condMutualInfo eA eB eC = G.condMutualInfo eB eA eC := by
  let σSwap : (β ⊕ (α ⊕ γ)) ≃ (α ⊕ (β ⊕ γ)) :=
    (Equiv.sumAssoc β α γ).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm β α) (Equiv.refl γ)).trans (Equiv.sumAssoc α β γ))
  have hBAC : (G.blockExtract (Sum.elim eB (Sum.elim eA eC))
      (Sum.elim eB (Sum.elim eA eC))).PosDef := by
    rw [show Sum.elim eB (Sum.elim eA eC) = Sum.elim eA (Sum.elim eB eC) ∘ σSwap by
      ext (b | (a | c)) <;> rfl]
    let eIdx :
        (Σ u : β ⊕ (α ⊕ γ), Fin (d (Sum.elim eA (Sum.elim eB eC) (σSwap u)))) ≃
          (Σ v : α ⊕ (β ⊕ γ), Fin (d (Sum.elim eA (Sum.elim eB eC) v))) :=
      Equiv.sigmaCongr σSwap (fun _ => Equiv.refl _)
    rw [show G.blockExtract (Sum.elim eA (Sum.elim eB eC) ∘ σSwap)
        (Sum.elim eA (Sum.elim eB eC) ∘ σSwap) =
      (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
        (Sum.elim eA (Sum.elim eB eC))).submatrix eIdx eIdx by
      ext ⟨u1, u2⟩ ⟨v1, v2⟩
      rw [Matrix.submatrix_apply, blockExtract_apply, blockExtract_apply]
      rfl]
    exact hABC.submatrix eIdx.injective
  rw [G.condMutualInfo_eq_three_schur hABC, G.condMutualInfo_eq_three_schur hBAC]
  let eIdxAB : (Σ u : β ⊕ α, Fin (d (Sum.elim eB eA u))) ≃
      (Σ v : α ⊕ β, Fin (d (Sum.elim eA eB v))) :=
    { toFun := fun | ⟨Sum.inl b, i⟩ => ⟨Sum.inr b, i⟩ | ⟨Sum.inr a, i⟩ => ⟨Sum.inl a, i⟩
      invFun := fun | ⟨Sum.inl a, i⟩ => ⟨Sum.inr a, i⟩ | ⟨Sum.inr b, i⟩ => ⟨Sum.inl b, i⟩
      left_inv := fun u => by rcases u with ⟨b | a, i⟩ <;> rfl
      right_inv := fun v => by rcases v with ⟨a | b, i⟩ <;> rfl }
  have h_det_swap :
      logDetHPD (G.condCov (Sum.elim eB eA) eC) =
        logDetHPD (G.condCov (Sum.elim eA eB) eC) := by
    unfold logDetHPD
    rw [show G.condCov (Sum.elim eB eA) eC =
        (G.condCov (Sum.elim eA eB) eC).submatrix eIdxAB eIdxAB by
      ext ⟨b | a, i⟩ ⟨b' | a', j⟩ <;>
        simp [condCov_def, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
          blockExtract_apply, eIdxAB], Matrix.det_submatrix_equiv_self]
  rw [h_det_swap]; ring

/-- Block-partition decomposition of `Σ_{AB|C}` along `sigmaSumEquiv eA eB`. -/
theorem condCov_sum_submatrix_eq_fromBlocks (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype γ] [DecidableEq γ] (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) :
    (G.condCov (Sum.elim eA eB) eC).submatrix
        (sigmaSumEquiv eA eB).symm (sigmaSumEquiv eA eB).symm =
      Matrix.fromBlocks (G.condCov eA eC) (G.condCrossCov eA eB eC)
        (G.condCrossCov eA eB eC)ᴴ (G.condCov eB eC) := by
  rw [G.condCrossCov_conjTranspose eA eB eC]
  ext (a | b) (a' | b') <;>
    simp [condCov_def, condCrossCov_def, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.mul_apply, blockExtract_apply, sigmaSumEquiv_symm_inl, sigmaSumEquiv_symm_inr,
      Matrix.fromBlocks]

private theorem condCov_sum_fromBlocks_posDef (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Finite α] [Finite β] [Fintype γ] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    (Matrix.fromBlocks (G.condCov eA eC) (G.condCrossCov eA eB eC)
      (G.condCrossCov eA eB eC)ᴴ (G.condCov eB eC)).PosDef := by
  rw [← G.condCov_sum_submatrix_eq_fromBlocks]
  exact (G.condCov_posDef (G.blockExtract_sumAssoc_posDef hABC)).submatrix
    (sigmaSumEquiv eA eB).symm.injective

/-- Non-negativity `0 ≤ I(V_A; V_B | V_C)` on every positive-definite support covariance. -/
theorem condMutualInfo_nonneg (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    0 ≤ G.condMutualInfo eA eB eC := by
  have hblocks := G.condCov_sum_fromBlocks_posDef hABC
  have hABC_cond := G.condCov_posDef (G.blockExtract_sumAssoc_posDef hABC)
  have hAC := G.condCov_posDef (G.blockExtract_ac_posDef hABC)
  have hBC := G.condCov_posDef (G.blockExtract_bc_posDef hABC)
  have hfischer : (G.condCov (Sum.elim eA eB) eC).det.re ≤
      (G.condCov eA eC).det.re * (G.condCov eB eC).det.re := by
    have hle := hblocks.posSemidef.det_fromBlocks_le
    rw [← Matrix.det_submatrix_equiv_self (sigmaSumEquiv eA eB).symm
        (G.condCov (Sum.elim eA eB) eC), G.condCov_sum_submatrix_eq_fromBlocks]
    rw [← ofReal_re_det_of_posDef hAC, ← ofReal_re_det_of_posDef hBC,
      ← ofReal_re_det_of_posDef hblocks, ← Complex.ofReal_mul] at hle
    exact_mod_cast hle
  rw [G.condMutualInfo_eq_three_schur hABC]
  unfold logDetHPD
  have hlog_le : Real.log (G.condCov (Sum.elim eA eB) eC).det.re ≤
      Real.log (G.condCov eA eC).det.re + Real.log (G.condCov eB eC).det.re := by
    rw [← Real.log_mul (re_det_pos_of_posDef hAC).ne' (re_det_pos_of_posDef hBC).ne']
    exact Real.log_le_log (re_det_pos_of_posDef hABC_cond) hfischer
  linarith

/-- Full equivalence `I(V_A; V_B | V_C) = 0 ↔ Σ_{A,B|C} = 0` on any HPD support covariance
(Appendix C `app:symbolic_dag`, `d`-separation criterion). -/
theorem condMutualInfo_eq_zero_iff_condCrossCov_eq_zero (G : LinearGaussianDAG M K d)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    G.condMutualInfo eA eB eC = 0 ↔ G.condCrossCov eA eB eC = 0 := by
  have hblocks := G.condCov_sum_fromBlocks_posDef hABC
  have hAC := G.condCov_posDef (G.blockExtract_ac_posDef hABC)
  have hBC := G.condCov_posDef (G.blockExtract_bc_posDef hABC)
  have hdet_eq : (G.condCov (Sum.elim eA eB) eC).det =
      (Matrix.fromBlocks (G.condCov eA eC) (G.condCrossCov eA eB eC)
        (G.condCrossCov eA eB eC)ᴴ (G.condCov eB eC)).det := by
    rw [← G.condCov_sum_submatrix_eq_fromBlocks, Matrix.det_submatrix_equiv_self]
  rw [G.condMutualInfo_eq_three_schur hABC, sub_eq_zero, eq_comm]
  unfold logDetHPD
  have hlog_iff : Real.log (G.condCov (Sum.elim eA eB) eC).det.re =
        Real.log (G.condCov eA eC).det.re + Real.log (G.condCov eB eC).det.re ↔
      (Matrix.fromBlocks (G.condCov eA eC) (G.condCrossCov eA eB eC)
        (G.condCrossCov eA eB eC)ᴴ (G.condCov eB eC)).det =
        (G.condCov eA eC).det * (G.condCov eB eC).det := by
    rw [← Real.log_mul (re_det_pos_of_posDef hAC).ne' (re_det_pos_of_posDef hBC).ne',
      hdet_eq, Real.log_injOn_pos.eq_iff (re_det_pos_of_posDef hblocks)
        (mul_pos (re_det_pos_of_posDef hAC) (re_det_pos_of_posDef hBC))]
    constructor
    · intro hre
      rw [← ofReal_re_det_of_posDef hblocks, ← ofReal_re_det_of_posDef hAC,
        ← ofReal_re_det_of_posDef hBC, ← Complex.ofReal_mul, hre]
    · intro hdet
      exact Complex.ofReal_injective (by
        rw [Complex.ofReal_mul, ofReal_re_det_of_posDef hblocks, hdet,
          ofReal_re_det_of_posDef hAC, ofReal_re_det_of_posDef hBC])
  exact hlog_iff.trans (Matrix.PosDef.det_fromBlocks_eq_iff hblocks)

private noncomputable def triadEquiv (d : Fin M → ℕ) {α β γ : Type*}
    (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) :
    ((Σ a : α, Fin (d (eA a))) ⊕ (Σ b : β, Fin (d (eB b)))) ⊕ (Σ c : γ, Fin (d (eC c))) ≃
      (Σ u : α ⊕ (β ⊕ γ), Fin (d (Sum.elim eA (Sum.elim eB eC) u))) where
  toFun
    | Sum.inl (Sum.inl ⟨a, i⟩) => ⟨Sum.inl a, i⟩
    | Sum.inl (Sum.inr ⟨b, i⟩) => ⟨Sum.inr (Sum.inl b), i⟩
    | Sum.inr ⟨c, i⟩ => ⟨Sum.inr (Sum.inr c), i⟩
  invFun
    | ⟨Sum.inl a, i⟩ => Sum.inl (Sum.inl ⟨a, i⟩)
    | ⟨Sum.inr (Sum.inl b), i⟩ => Sum.inl (Sum.inr ⟨b, i⟩)
    | ⟨Sum.inr (Sum.inr c), i⟩ => Sum.inr ⟨c, i⟩
  left_inv x := by rcases x with (⟨a, i⟩ | ⟨b, i⟩) | ⟨c, i⟩ <;> rfl
  right_inv y := by rcases y with ⟨a | (b | c), i⟩ <;> rfl

/-- Measure-theoretic identification (Proposition 1 part (b), `prop:cmi_schur`). -/
theorem condMutualInfoRV_blockVec_eq_ofReal_condMutualInfo (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    InformationTheory.condMutualInfoRV (G.blockVec eA) (G.blockVec eB) (G.blockVec eC)
        G.dagMeasure = ENNReal.ofReal (G.condMutualInfo eA eB eC) := by
  let eT := triadEquiv d eA eB eC
  let S := (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
    (Sum.elim eA (Sum.elim eB eC))).submatrix eT eT
  have hS_pd : S.PosDef := hABC.submatrix eT.injective
  have hS_all : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
      (Sum.elim eA (Sum.elim eB eC))).PosSemidef := by
    rw [LinearGaussianDAG.blockExtract_eq_submatrix]
    exact (G.globalCov_posSemidef (G.globalNoiseCov_posSemidef_of_blocks hroot hnoise)).submatrix _
  have hlaw := (G.hasLaw_blockVec hroot hnoise
      (Sum.elim eA (Sum.elim eB eC))).comp_properComplexGaussianMeasure hS_all eT
  have hcmi :=
    PaperLib.InformationTheory.condMutualInfoRV_blocks_properComplexGaussian hS_pd hlaw
  have hA : (fun ω => (G.blockVec (Sum.elim eA (Sum.elim eB eC)) ω ∘ eT) ∘
      Sum.inl ∘ Sum.inl) = G.blockVec eA := by
    funext ω ⟨a, i⟩; simp only [Function.comp_apply, blockVec_apply, eT, triadEquiv]; rfl
  have hB : (fun ω => (G.blockVec (Sum.elim eA (Sum.elim eB eC)) ω ∘ eT) ∘
      Sum.inl ∘ Sum.inr) = G.blockVec eB := by
    funext ω ⟨b, i⟩; simp only [Function.comp_apply, blockVec_apply, eT, triadEquiv]; rfl
  have hC : (fun ω => (G.blockVec (Sum.elim eA (Sum.elim eB eC)) ω ∘ eT) ∘
      Sum.inr) = G.blockVec eC := by
    funext ω ⟨c, i⟩; simp only [Function.comp_apply, blockVec_apply, eT, triadEquiv]; rfl
  rw [hA, hB, hC] at hcmi
  have hS₁₁ : S.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) = G.blockExtract eA eA := by
    ext ⟨a, i⟩ ⟨a', j⟩; simp [S, eT, triadEquiv, blockExtract_apply]
  have hS₁₃ : S.submatrix (Sum.inl ∘ Sum.inl) Sum.inr = G.blockExtract eA eC := by
    ext ⟨a, i⟩ ⟨c, j⟩; simp [S, eT, triadEquiv, blockExtract_apply]
  have hS₃₃ : S.submatrix Sum.inr Sum.inr = G.blockExtract eC eC := by
    ext ⟨c, i⟩ ⟨c', j⟩; simp [S, eT, triadEquiv, blockExtract_apply]
  have hAC_schur :
      Matrix.schurComplement (S.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
        (S.submatrix (Sum.inl ∘ Sum.inl) Sum.inr) (S.submatrix Sum.inr Sum.inr) =
        G.condCov eA eC := by
    rw [condCov, hS₁₁, hS₁₃, hS₃₃]
  have hABC_schur :
      Matrix.schurComplement (S.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
        (S.submatrix (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))
        (S.submatrix (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
          (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)) =
        G.condCov eA (Sum.elim eB eC) := by
    rw [condCov, hS₁₁]
    refine condCov_submatrix_right_eq (sigmaSumEquiv eB eC).symm ?_ ?_
    · ext (⟨b, i⟩ | ⟨c, i⟩) (⟨b', j⟩ | ⟨c', j⟩) <;>
        simp [S, eT, triadEquiv, blockExtract_apply, sigmaSumEquiv_symm_inl, sigmaSumEquiv_symm_inr]
    · ext ⟨a, i⟩ (⟨b, j⟩ | ⟨c, j⟩) <;>
        simp [S, eT, triadEquiv, blockExtract_apply, sigmaSumEquiv_symm_inl, sigmaSumEquiv_symm_inr]
  rw [hcmi, hAC_schur, hABC_schur]; rfl

/-- Real-valued identification `(condMutualInfoRV V_A V_B V_C dagMeasure).toReal = condMutualInfo`
(Proposition 1 part (b)). -/
theorem toReal_condMutualInfoRV_blockVec_eq (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    (InformationTheory.condMutualInfoRV (G.blockVec eA) (G.blockVec eB) (G.blockVec eC)
        G.dagMeasure).toReal = G.condMutualInfo eA eB eC := by
  rw [G.condMutualInfoRV_blockVec_eq_ofReal_condMutualInfo hroot hnoise hABC,
    ENNReal.toReal_ofReal (G.condMutualInfo_nonneg hABC)]

/-- Full 3-way `d`-separation characterization (Appendix C): under positive-definite support
covariance, `V_A ⟂ᵢ[V_C] V_B ↔ I(V_A; V_B | V_C) = 0 ↔ Σ_{A,B|C} = 0`. -/
theorem condIndepFun_blockVec_iff_condMutualInfo_eq_zero (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    ((G.blockVec eA) ⟂ᵢ[(G.blockVec eC), G.measurable_blockVec eC; G.dagMeasure]
      (G.blockVec eB)) ↔ G.condMutualInfo eA eB eC = 0 := by
  rw [← InformationTheory.condMutualInfoRV_eq_zero_iff_condIndepFun
      (G.measurable_blockVec eA) (G.measurable_blockVec eB) (G.measurable_blockVec eC),
    G.condMutualInfoRV_blockVec_eq_ofReal_condMutualInfo hroot hnoise hABC, ENNReal.ofReal_eq_zero]
  exact ⟨fun h => le_antisymm h (G.condMutualInfo_nonneg hABC), fun h => h.le⟩

theorem condIndepFun_blockVec_iff_condCrossCov_eq_zero (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α β γ : Type*} [Finite α] [Finite β] [Fintype γ] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    ((G.blockVec eA) ⟂ᵢ[(G.blockVec eC), G.measurable_blockVec eC; G.dagMeasure]
      (G.blockVec eB)) ↔ G.condCrossCov eA eB eC = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  exact (G.condIndepFun_blockVec_iff_condMutualInfo_eq_zero hroot hnoise hABC).trans
    (G.condMutualInfo_eq_zero_iff_condCrossCov_eq_zero hABC)

/-- Permutation covariance of conditional covariance `Σ_{A|X}` under node reorderings
`σA : α' ≃ α` and `σX : ξ' ≃ ξ` (`sec03_cmi.tex:27-29`). -/
theorem condCov_reindex (G : LinearGaussianDAG M K d) {α α' ξ ξ' : Type*}
    [Fintype ξ] [Fintype ξ'] [DecidableEq ξ] [DecidableEq ξ']
    (eA : α → Fin M) (eX : ξ → Fin M) (σA : α' ≃ α) (σX : ξ' ≃ ξ) :
    G.condCov (eA ∘ σA) (eX ∘ σX) =
      (G.condCov eA eX).submatrix
        (Equiv.sigmaCongr σA fun _ => Equiv.refl _)
        (Equiv.sigmaCongr σA fun _ => Equiv.refl _) := by
  let eIdxA : (Σ a' : α', Fin (d ((eA ∘ σA) a'))) ≃ (Σ a : α, Fin (d (eA a))) :=
    Equiv.sigmaCongr σA fun _ => Equiv.refl _
  let eIdxX : (Σ x' : ξ', Fin (d ((eX ∘ σX) x'))) ≃ (Σ x : ξ, Fin (d (eX x))) :=
    Equiv.sigmaCongr σX fun _ => Equiv.refl _
  have hAA : G.blockExtract (eA ∘ σA) (eA ∘ σA) =
      (G.blockExtract eA eA).submatrix eIdxA eIdxA := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.submatrix_apply, blockExtract_apply, Function.comp_apply, eIdxA,
      Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, Equiv.trans_apply,
      Equiv.coe_fn_mk, Equiv.refl_apply]
  have hAX : G.blockExtract (eA ∘ σA) (eX ∘ σX) =
      (G.blockExtract eA eX).submatrix eIdxA eIdxX := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.submatrix_apply, blockExtract_apply, Function.comp_apply, eIdxA, eIdxX,
      Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, Equiv.trans_apply,
      Equiv.coe_fn_mk, Equiv.refl_apply]
  have hXA : G.blockExtract (eX ∘ σX) (eA ∘ σA) =
      (G.blockExtract eX eA).submatrix eIdxX eIdxA := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.submatrix_apply, blockExtract_apply, Function.comp_apply, eIdxA, eIdxX,
      Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, Equiv.trans_apply,
      Equiv.coe_fn_mk, Equiv.refl_apply]
  have hXX : G.blockExtract (eX ∘ σX) (eX ∘ σX) =
      (G.blockExtract eX eX).submatrix eIdxX eIdxX := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.submatrix_apply, blockExtract_apply, Function.comp_apply, eIdxX,
      Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, Equiv.trans_apply,
      Equiv.coe_fn_mk, Equiv.refl_apply]
  change G.condCov (eA ∘ σA) (eX ∘ σX) = (G.condCov eA eX).submatrix eIdxA eIdxA
  rw [condCov_def, condCov_def, hAA, hAX, hXA, hXX, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  ext u v; rfl

/-- Invariance of `log det Σ_{A|X}` under node reorderings `σA : α' ≃ α` and `σX : ξ' ≃ ξ`
(`sec03_cmi.tex:27-29`). -/
theorem logDetHPD_condCov_reindex (G : LinearGaussianDAG M K d) {α α' ξ ξ' : Type*}
    [Fintype α] [Fintype α'] [Fintype ξ] [Fintype ξ']
    [DecidableEq α] [DecidableEq α'] [DecidableEq ξ] [DecidableEq ξ']
    (eA : α → Fin M) (eX : ξ → Fin M) (σA : α' ≃ α) (σX : ξ' ≃ ξ) :
    logDetHPD (G.condCov (eA ∘ σA) (eX ∘ σX)) = logDetHPD (G.condCov eA eX) := by
  unfold logDetHPD
  rw [G.condCov_reindex eA eX σA σX, Matrix.det_submatrix_equiv_self]

/-- Invariance of conditional differential entropy `h(V_A | V_C)` under node reorderings
(`sec03_cmi.tex:27-29`). -/
theorem condDiffEntropy_reindex (G : LinearGaussianDAG M K d) {α α' γ γ' : Type*}
    [Fintype α] [Fintype α'] [Fintype γ] [Fintype γ']
    [DecidableEq α] [DecidableEq α'] [DecidableEq γ] [DecidableEq γ']
    (eA : α → Fin M) (eC : γ → Fin M) (σA : α' ≃ α) (σC : γ' ≃ γ) :
    G.condDiffEntropy (eA ∘ σA) (eC ∘ σC) = G.condDiffEntropy eA eC := by
  unfold condDiffEntropy
  have hcard : Fintype.card (Σ a' : α', Fin (d ((eA ∘ σA) a'))) =
      Fintype.card (Σ a : α, Fin (d (eA a))) :=
    Fintype.card_congr (Equiv.sigmaCongr σA fun _ => Equiv.refl _)
  rw [G.logDetHPD_condCov_reindex eA eC σA σC, hcard]

/-- Invariance of conditional mutual information `I(V_A; V_B | V_C)` under arbitrary node
reorderings `σA : α' ≃ α`, `σB : β' ≃ β`, and `σC : γ' ≃ γ` (`sec03_cmi.tex:27-29`). -/
theorem condMutualInfo_reindex (G : LinearGaussianDAG M K d) {α α' β β' γ γ' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [Fintype γ] [Fintype γ']
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']
    [DecidableEq γ] [DecidableEq γ']
    (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M)
    (σA : α' ≃ α) (σB : β' ≃ β) (σC : γ' ≃ γ) :
    G.condMutualInfo (eA ∘ σA) (eB ∘ σB) (eC ∘ σC) = G.condMutualInfo eA eB eC := by
  unfold condMutualInfo
  have hsum : Sum.elim (eB ∘ σB) (eC ∘ σC) = Sum.elim eB eC ∘ Equiv.sumCongr σB σC := by
    ext (b | c) <;> rfl
  rw [hsum, G.logDetHPD_condCov_reindex eA eC σA σC,
    G.logDetHPD_condCov_reindex eA (Sum.elim eB eC) σA (Equiv.sumCongr σB σC)]

end LinearGaussianDAG

end Papers.arxiv_2606_22301
