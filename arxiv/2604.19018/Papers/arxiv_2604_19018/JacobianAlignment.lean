module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Skifstad, Xinyue Annie Yang, Glen
   Chou, "Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal
   Control", arXiv:2604.19018 (v1), https://arxiv.org/abs/2604.19018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.NuclearNorm

import PaperLib.Analysis.Matrix.OrthogonalProcrustes

/-!
# Layer-Wise Jacobian Subspace Alignment and `Dist-n` Diversity Score

Formalization of Section 5.1 (Layer-Wise Jacobian Coupling, Eqs. (24a)–(24b)) and Appendix E
(Eq. (30), `Dist-n`) of Julian Skifstad, Xinyue Annie Yang, and Glen Chou, *"Local Linearity of
LLMs Enables Activation Steering via Model-Based Linear Optimal Control"* (`arXiv:2604.19018v1`):

- **Nuclear–Frobenius bounds**:
  `Papers.arxiv_2604_19018.nuclearNorm_transpose_mul_le_frobenius_mul`
  ($\|B^\top C\|_* \le \|B\|_F \|C\|_F$),
  `Papers.arxiv_2604_19018.frobenius_norm_isometry_mul_left`, and
  `Papers.arxiv_2604_19018.frobenius_norm_mul_orthogonal_right`.
- **Factor-level subspace similarity** (Eqs. (24a)–(24b)):
  `Papers.arxiv_2604_19018.subspaceCouplingMatrix` ($A = (U_W \Sigma_W)^\top (U_X \Sigma_X)$),
  `Papers.arxiv_2604_19018.subspaceSimilarityFromFactors`, bounds in `[0, 1]`, symmetry,
  unit self-alignment, vanishing under orthogonality, and orthogonal gauge invariance.
- **Matrix-level top-`m` SVD subspace similarity** (Section 5.1):
  `Papers.arxiv_2604_19018.svdTopLeftBasis`,
  `Papers.arxiv_2604_19018.svdTopSingularDiag`, and
  `Papers.arxiv_2604_19018.subspaceSimilarity` built on `Matrix.canonicalFullSVD`, together with
  `IsFullSVD` bridges showing invariance across arbitrary valid full SVDs under a cutoff spectral
  gap (and unconditionally at $m = d$).
- **Appendix E `Dist-n` diversity score**:
  `Papers.arxiv_2604_19018.ngrams` and
  `Papers.arxiv_2604_19018.distNGramScore`, with `[0, 1]` bounds, saturation at `1` for
  duplicate-free $n$-grams, and vanishing on empty $n$-gram lists.

## Source correspondence

- `arxiv_version.tex`, Section 5.1 (Layer-Wise Jacobian Coupling, Eqs. (24a)–(24b)) and
  Appendix E (Eq. (30)).
-/

public section

namespace Papers.arxiv_2604_19018

/-! ### 1. Nuclear–Frobenius Inequalities -/

section NuclearFrobenius

open scoped Matrix Matrix.Norms.Frobenius

/-- Cauchy–Schwarz inequality for the matrix nuclear norm of a Gram-like product:
$\|B^\top C\|_* \le \|B\|_F \|C\|_F$. -/
theorem nuclearNorm_transpose_mul_le_frobenius_mul {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (B C : Matrix d m ℝ) :
    Matrix.nuclearNorm (Bᵀ * C) ≤ ‖B‖ * ‖C‖ := by
  by_cases hB : ‖B‖ = 0
  · have hB0 : B = 0 := norm_eq_zero.mp hB
    rw [hB0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.nuclearNorm_zero, norm_zero, zero_mul]
  · by_cases hC : ‖C‖ = 0
    · have hC0 : C = 0 := norm_eq_zero.mp hC
      rw [hC0, Matrix.mul_zero, Matrix.nuclearNorm_zero, norm_zero, mul_zero]
    · have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB)
      have hCpos : 0 < ‖C‖ := lt_of_le_of_ne (norm_nonneg C) (Ne.symm hC)
      let L : Matrix d m ℝ := ‖B‖⁻¹ • B
      let M : Matrix d m ℝ := ‖C‖⁻¹ • C
      have hL : ‖L‖ = 1 := by
        simp only [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBpos.le),
          inv_mul_cancel₀ hBpos.ne']
      have hM : ‖M‖ = 1 := by
        simp only [M, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hCpos.le),
          inv_mul_cancel₀ hCpos.ne']
      have hLM : Lᵀ * M = (‖B‖⁻¹ * ‖C‖⁻¹) • (Bᵀ * C) := by
        simp only [L, M, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_comm ‖B‖⁻¹ ‖C‖⁻¹]
      have hbound := Matrix.two_mul_nuclearNorm_transpose_mul_le_sq_add_sq L M
      rw [hL, hM, hLM, Matrix.nuclearNorm_smul,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hBpos.le) (inv_nonneg.mpr hCpos.le))] at hbound
      have hmul : ‖B‖⁻¹ * ‖C‖⁻¹ * Matrix.nuclearNorm (Bᵀ * C) ≤ 1 := by linarith
      have hprod : 0 < ‖B‖ * ‖C‖ := mul_pos hBpos hCpos
      calc
        Matrix.nuclearNorm (Bᵀ * C)
            = (‖B‖ * ‖C‖) * (‖B‖⁻¹ * ‖C‖⁻¹ * Matrix.nuclearNorm (Bᵀ * C)) := by
              field_simp [hBpos.ne', hCpos.ne']
        _ ≤ (‖B‖ * ‖C‖) * 1 := mul_le_mul_of_nonneg_left hmul hprod.le
        _ = ‖B‖ * ‖C‖ := mul_one _

/-- Left multiplication by a matrix with orthonormal columns (`Uᵀ * U = 1`) preserves the
Frobenius norm: $\|U S\|_F = \|S\|_F$. -/
theorem frobenius_norm_isometry_mul_left {d m k : Type*}
    [Fintype d] [Fintype m] [Fintype k] [DecidableEq m]
    {U : Matrix d m ℝ} (hU : Uᵀ * U = 1) (S : Matrix m k ℝ) :
    ‖U * S‖ = ‖S‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U S, hU, Matrix.one_mul]

/-- Right multiplication by a matrix satisfying `P * Pᵀ = 1` preserves the Frobenius norm:
$\|S P\|_F = \|S\|_F$. -/
theorem frobenius_norm_mul_orthogonal_right {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq k]
    (S : Matrix m k ℝ) {P : Matrix k k ℝ} (hP : P * Pᵀ = 1) :
    ‖S * P‖ = ‖S‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc Sᵀ (S * P) Pᵀ, Matrix.mul_assoc S P Pᵀ, hP, Matrix.mul_one]

end NuclearFrobenius

/-! ### 2. Factor-Level Subspace Similarity (Eqs. (24a)–(24b)) -/

section SubspaceSimilarityFactors

open scoped Matrix Matrix.Norms.Frobenius

/-- Subspace coupling matrix $A := (U_W \Sigma_W)^\top (U_X \Sigma_X)$
(Eq. (24b)). -/
def subspaceCouplingMatrix {d m : Type*} [Fintype d] [Fintype m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ) : Matrix m m ℝ :=
  (UW * SW)ᵀ * (UX * SX)

/-- Definitional expansion of `subspaceCouplingMatrix`. -/
theorem subspaceCouplingMatrix_def {d m : Type*} [Fintype d] [Fintype m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ) :
    subspaceCouplingMatrix UW SW UX SX = (UW * SW)ᵀ * (UX * SX) := by rfl

/-- Transposing `subspaceCouplingMatrix` swaps the left and right matrix factors. -/
@[simp, grind =]
theorem transpose_subspaceCouplingMatrix {d m : Type*} [Fintype d] [Fintype m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ) :
    (subspaceCouplingMatrix UW SW UX SX)ᵀ = subspaceCouplingMatrix UX SX UW SW := by
  rw [subspaceCouplingMatrix_def, subspaceCouplingMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Factored form $A = \Sigma_W^\top (U_W^\top U_X) \Sigma_X$ of `subspaceCouplingMatrix`. -/
theorem subspaceCouplingMatrix_eq_transpose_mul {d m : Type*} [Fintype d] [Fintype m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ) :
    subspaceCouplingMatrix UW SW UX SX = SWᵀ * (UWᵀ * UX) * SX := by
  rw [subspaceCouplingMatrix_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Factor-level top-$m$ subspace similarity score
$\|A\|_* / (\|\Sigma_W\|_F \|\Sigma_X\|_F)$ from Eq. (24a), returning
`0` by totalized division when either singular-value factor is zero. -/
noncomputable def subspaceSimilarityFromFactors {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ) : ℝ :=
  Matrix.nuclearNorm (subspaceCouplingMatrix UW SW UX SX) / (‖SW‖ * ‖SX‖)

/-- Definitional expansion of `subspaceSimilarityFromFactors`. -/
theorem subspaceSimilarityFromFactors_def {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ) :
    subspaceSimilarityFromFactors UW SW UX SX =
      Matrix.nuclearNorm (subspaceCouplingMatrix UW SW UX SX) / (‖SW‖ * ‖SX‖) := by rfl

/-- `subspaceSimilarityFromFactors` is nonnegative. -/
theorem subspaceSimilarityFromFactors_nonneg {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ) :
    0 ≤ subspaceSimilarityFromFactors UW SW UX SX := by
  rw [subspaceSimilarityFromFactors_def]
  exact div_nonneg (Matrix.nuclearNorm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Symmetry of `subspaceSimilarityFromFactors` in the two subspace factorizations. -/
theorem subspaceSimilarityFromFactors_symm {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ) :
    subspaceSimilarityFromFactors UW SW UX SX =
      subspaceSimilarityFromFactors UX SX UW SW := by
  rw [subspaceSimilarityFromFactors_def, subspaceSimilarityFromFactors_def,
    ← transpose_subspaceCouplingMatrix UX SX UW SW, Matrix.nuclearNorm_transpose,
    mul_comm ‖SW‖ ‖SX‖]

/-- Nuclear-norm bound $\|A\|_* \le \|\Sigma_W\|_F \|\Sigma_X\|_F$ when $U_W$ and $U_X$ have
orthonormal columns. -/
theorem nuclearNorm_subspaceCouplingMatrix_le {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ)
    (hUW : UWᵀ * UW = 1) (hUX : UXᵀ * UX = 1) :
    Matrix.nuclearNorm (subspaceCouplingMatrix UW SW UX SX) ≤ ‖SW‖ * ‖SX‖ := by
  rw [subspaceCouplingMatrix_def]
  calc
    Matrix.nuclearNorm ((UW * SW)ᵀ * (UX * SX))
        ≤ ‖UW * SW‖ * ‖UX * SX‖ := nuclearNorm_transpose_mul_le_frobenius_mul _ _
    _ = ‖SW‖ * ‖SX‖ := by
      rw [frobenius_norm_isometry_mul_left hUW SW, frobenius_norm_isometry_mul_left hUX SX]

/-- Upper bound `subspaceSimilarityFromFactors ≤ 1` for orthonormal-column basis matrices. -/
theorem subspaceSimilarityFromFactors_le_one {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ)
    (hUW : UWᵀ * UW = 1) (hUX : UXᵀ * UX = 1) :
    subspaceSimilarityFromFactors UW SW UX SX ≤ 1 := by
  rw [subspaceSimilarityFromFactors_def]
  have hle := nuclearNorm_subspaceCouplingMatrix_le UW SW UX SX hUW hUX
  by_cases hden : ‖SW‖ * ‖SX‖ = 0
  · rw [hden, div_zero]
    norm_num
  · exact (div_le_one (lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Ne.symm hden))).mpr hle

/-- Membership `subspaceSimilarityFromFactors ∈ [0, 1]` for orthonormal-column bases. -/
theorem subspaceSimilarityFromFactors_mem_Icc {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ)
    (hUW : UWᵀ * UW = 1) (hUX : UXᵀ * UX = 1) :
    subspaceSimilarityFromFactors UW SW UX SX ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨subspaceSimilarityFromFactors_nonneg UW SW UX SX,
    subspaceSimilarityFromFactors_le_one UW SW UX SX hUW hUX⟩

/-- Nuclear norm of the scaled self-coupling matrix `(U_W S_W)ᵀ (U_W (c • S_W))` equals
`|c| * ‖S_W‖_F²` when `U_Wᵀ * U_W = 1`. -/
theorem nuclearNorm_subspaceCouplingMatrix_smul_self {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ) (c : ℝ) (hUW : UWᵀ * UW = 1) :
    Matrix.nuclearNorm (subspaceCouplingMatrix UW SW UW (c • SW)) = |c| * ‖SW‖ ^ 2 := by
  have hcouple : subspaceCouplingMatrix UW SW UW (c • SW) = c • (SWᵀ * SW) := by
    rw [subspaceCouplingMatrix_eq_transpose_mul, hUW, Matrix.mul_one, Matrix.mul_smul]
  have hpsd : (SWᵀ * SW).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self SW
  rw [hcouple, Matrix.nuclearNorm_smul, Matrix.nuclearNorm_of_posSemidef hpsd,
    ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]

/-- Nuclear norm of the self-coupling matrix `(U_W S_W)ᵀ (U_W S_W)` equals `‖S_W‖_F²` when
`U_Wᵀ * U_W = 1`. -/
theorem nuclearNorm_subspaceCouplingMatrix_self {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ) (hUW : UWᵀ * UW = 1) :
    Matrix.nuclearNorm (subspaceCouplingMatrix UW SW UW SW) = ‖SW‖ ^ 2 := by
  simpa only [one_smul, abs_one, one_mul] using
    nuclearNorm_subspaceCouplingMatrix_smul_self UW SW 1 hUW

/-- Perfect self-alignment `subspaceSimilarityFromFactors UW SW UW SW = 1` whenever
`UWᵀ * UW = 1` and `SW ≠ 0`. -/
theorem subspaceSimilarityFromFactors_self {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (hUW : UWᵀ * UW = 1) (hSW : SW ≠ 0) :
    subspaceSimilarityFromFactors UW SW UW SW = 1 := by
  rw [subspaceSimilarityFromFactors_def,
    nuclearNorm_subspaceCouplingMatrix_self UW SW hUW, ← sq]
  exact div_self (pow_ne_zero 2 (mt norm_eq_zero.mp hSW))

/-- Scaling the second singular-value factor by a nonzero scalar preserves perfect alignment
for identical left bases (`subspaceSimilarityFromFactors UW SW UW (c • SW) = 1`). -/
theorem subspaceSimilarityFromFactors_smul_self {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ) {c : ℝ}
    (hUW : UWᵀ * UW = 1) (hSW : SW ≠ 0) (hc : c ≠ 0) :
    subspaceSimilarityFromFactors UW SW UW (c • SW) = 1 := by
  rw [subspaceSimilarityFromFactors_def,
    nuclearNorm_subspaceCouplingMatrix_smul_self UW SW c hUW, norm_smul, Real.norm_eq_abs]
  have hnorm : ‖SW‖ ≠ 0 := mt norm_eq_zero.mp hSW
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  field_simp [hnorm, habs]

/-- Orthogonal subspaces (`UWᵀ * UX = 0`) have zero subspace similarity. -/
theorem subspaceSimilarityFromFactors_eq_zero_of_orthogonal {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ)
    (hOrth : UWᵀ * UX = 0) :
    subspaceSimilarityFromFactors UW SW UX SX = 0 := by
  rw [subspaceSimilarityFromFactors_def, subspaceCouplingMatrix_eq_transpose_mul,
    hOrth, Matrix.mul_zero, Matrix.zero_mul, Matrix.nuclearNorm_zero, zero_div]

private lemma subspaceCouplingMatrix_gauge_left {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ)
    (P : Matrix m m ℝ) (hPPt : P * Pᵀ = 1) :
    subspaceCouplingMatrix (UW * P) (Pᵀ * SW * P) UX SX =
      Pᵀ * subspaceCouplingMatrix UW SW UX SX := by
  rw [subspaceCouplingMatrix_def, subspaceCouplingMatrix_def]
  have hfac : (UW * P) * (Pᵀ * SW * P) = (UW * SW) * P := by
    calc
      (UW * P) * (Pᵀ * SW * P)
          = UW * (P * Pᵀ) * SW * P := by simp only [Matrix.mul_assoc]
      _ = (UW * SW) * P := by rw [hPPt, Matrix.mul_one, Matrix.mul_assoc]
  rw [hfac, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Left orthogonal gauge invariance of `subspaceSimilarityFromFactors` under rotating
`U_W ↦ U_W * P` and conjugating `S_W ↦ Pᵀ * S_W * P` for `P * Pᵀ = 1`. -/
theorem subspaceSimilarityFromFactors_gauge_invariant_of_mul_transpose {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ)
    (P : Matrix m m ℝ) (hPPt : P * Pᵀ = 1) :
    subspaceSimilarityFromFactors (UW * P) (Pᵀ * SW * P) UX SX =
      subspaceSimilarityFromFactors UW SW UX SX := by
  rw [subspaceSimilarityFromFactors_def, subspaceSimilarityFromFactors_def,
    subspaceCouplingMatrix_gauge_left UW SW UX SX P hPPt]
  have hPt_orth : (Pᵀ)ᵀ * Pᵀ = 1 := by simpa only [Matrix.transpose_transpose] using hPPt
  rw [Matrix.nuclearNorm_mul_left_of_transpose_mul_self hPt_orth,
    Matrix.mul_assoc Pᵀ SW P, frobenius_norm_isometry_mul_left hPt_orth (SW * P),
    frobenius_norm_mul_orthogonal_right SW hPPt]

/-- Left orthogonal gauge invariance of `subspaceSimilarityFromFactors` under rotating
`U_W ↦ U_W * P` and conjugating `S_W ↦ Pᵀ * S_W * P` for orthogonal `P` (`Pᵀ * P = 1`). -/
theorem subspaceSimilarityFromFactors_gauge_invariant {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ)
    (P : Matrix m m ℝ) (hP : Pᵀ * P = 1) :
    subspaceSimilarityFromFactors (UW * P) (Pᵀ * SW * P) UX SX =
      subspaceSimilarityFromFactors UW SW UX SX :=
  subspaceSimilarityFromFactors_gauge_invariant_of_mul_transpose UW SW UX SX P
    (mul_eq_one_comm.mp hP)

/-- Right orthogonal gauge invariance of `subspaceSimilarityFromFactors` under rotating
`U_X ↦ U_X * Q` and conjugating `S_X ↦ Qᵀ * S_X * Q` for orthogonal `Q` (`Qᵀ * Q = 1`). -/
theorem subspaceSimilarityFromFactors_gauge_invariant_right {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ)
    (Q : Matrix m m ℝ) (hQ : Qᵀ * Q = 1) :
    subspaceSimilarityFromFactors UW SW (UX * Q) (Qᵀ * SX * Q) =
      subspaceSimilarityFromFactors UW SW UX SX := by
  rw [subspaceSimilarityFromFactors_symm UW SW (UX * Q) (Qᵀ * SX * Q),
    subspaceSimilarityFromFactors_gauge_invariant UX SX UW SW Q hQ,
    subspaceSimilarityFromFactors_symm UX SX UW SW]

/-- Simultaneous two-sided orthogonal gauge invariance of `subspaceSimilarityFromFactors`. -/
theorem subspaceSimilarityFromFactors_gauge_invariant_both {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq m]
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ)
    (P Q : Matrix m m ℝ) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    subspaceSimilarityFromFactors (UW * P) (Pᵀ * SW * P) (UX * Q) (Qᵀ * SX * Q) =
      subspaceSimilarityFromFactors UW SW UX SX := by
  rw [subspaceSimilarityFromFactors_gauge_invariant UW SW (UX * Q) (Qᵀ * SX * Q) P hP,
    subspaceSimilarityFromFactors_gauge_invariant_right UW SW UX SX Q hQ]

/-- Ambient orthogonal invariance: left-multiplying both basis matrices `U_W, U_X` by the same
orthogonal matrix `Q` (`Qᵀ * Q = 1`) preserves both the coupling matrix and the similarity
score. -/
theorem subspaceSimilarityFromFactors_ambient_orthogonal {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq d] [DecidableEq m]
    (Q : Matrix d d ℝ) (hQ : Qᵀ * Q = 1)
    (UW : Matrix d m ℝ) (SW : Matrix m m ℝ)
    (UX : Matrix d m ℝ) (SX : Matrix m m ℝ) :
    subspaceSimilarityFromFactors (Q * UW) SW (Q * UX) SX =
      subspaceSimilarityFromFactors UW SW UX SX := by
  have hU : (Q * UW)ᵀ * (Q * UX) = UWᵀ * UX := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q UX, hQ, Matrix.one_mul]
  have hcouple : subspaceCouplingMatrix (Q * UW) SW (Q * UX) SX =
      subspaceCouplingMatrix UW SW UX SX := by
    rw [subspaceCouplingMatrix_eq_transpose_mul, subspaceCouplingMatrix_eq_transpose_mul, hU]
  rw [subspaceSimilarityFromFactors_def, hcouple, subspaceSimilarityFromFactors_def]

end SubspaceSimilarityFactors

/-! ### 3. Matrix-Level Top-`m` SVD Subspace Similarity -/

section SVDSimilarity

open scoped Matrix Matrix.Norms.Frobenius

/-- Top-$m$ left singular-vector matrix $U^{(m)} \in \mathbb{R}^{d \times m}$ extracted from a
full SVD `D : Matrix.FullSVD d d` (`m ≤ d`). -/
def svdTopLeftBasis {d : ℕ} (D : Matrix.FullSVD d d) (m : ℕ) (hm : m ≤ d) :
    Matrix (Fin d) (Fin m) ℝ :=
  D.U.submatrix id (Fin.castLE hm)

/-- Definitional expansion of `svdTopLeftBasis`. -/
theorem svdTopLeftBasis_def {d : ℕ} (D : Matrix.FullSVD d d) (m : ℕ) (hm : m ≤ d) :
    svdTopLeftBasis D m hm = D.U.submatrix id (Fin.castLE hm) := by rfl

/-- Entrywise evaluation of `svdTopLeftBasis`. -/
@[simp, grind =]
theorem svdTopLeftBasis_apply {d : ℕ} (D : Matrix.FullSVD d d) (m : ℕ) (hm : m ≤ d)
    (i : Fin d) (j : Fin m) :
    svdTopLeftBasis D m hm i j = D.U i (Fin.castLE hm j) := by rfl

/-- The truncated top-$m$ left singular basis of any valid full SVD has orthonormal columns. -/
theorem transpose_svdTopLeftBasis_mul_self {d : ℕ} {D : Matrix.FullSVD d d}
    {W : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsFullSVD W) (m : ℕ) (hm : m ≤ d) :
    (svdTopLeftBasis D m hm)ᵀ * svdTopLeftBasis D m hm = 1 := by
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
  ext a b
  have hab : (D.Uᵀ * D.U) (Fin.castLE hm a) (Fin.castLE hm b) =
      (1 : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hm a) (Fin.castLE hm b) :=
    congrFun (congrFun hUgram _) _
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, svdTopLeftBasis_apply,
    Matrix.one_apply, (Fin.castLE_injective hm).eq_iff] using hab

/-- Top-$m$ diagonal singular-value matrix $\Sigma^{(m)} \in \mathbb{R}^{m \times m}$ extracted
from a full SVD `D : Matrix.FullSVD d d` (`m ≤ d`). -/
def svdTopSingularDiag {d : ℕ} (D : Matrix.FullSVD d d) (m : ℕ) (hm : m ≤ d) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i : Fin m ↦
    D.s ⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hm, lt_of_lt_of_le i.2 hm⟩⟩)

/-- Definitional expansion of `svdTopSingularDiag`. -/
theorem svdTopSingularDiag_def {d : ℕ} (D : Matrix.FullSVD d d) (m : ℕ) (hm : m ≤ d) :
    svdTopSingularDiag D m hm =
      Matrix.diagonal (fun i : Fin m ↦
        D.s ⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hm, lt_of_lt_of_le i.2 hm⟩⟩) := by rfl

/-- Entrywise evaluation of `svdTopSingularDiag`. -/
@[simp, grind =]
theorem svdTopSingularDiag_apply {d : ℕ} (D : Matrix.FullSVD d d) (m : ℕ) (hm : m ≤ d)
    (i j : Fin m) :
    svdTopSingularDiag D m hm i j =
      if i = j then
        D.s ⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hm, lt_of_lt_of_le i.2 hm⟩⟩
      else 0 := by rfl

/-- For any nonzero matrix `W` and truncation dimension `m > 0`, the top-$m$ singular-value
diagonal matrix of a valid full SVD of `W` is nonzero. -/
theorem svdTopSingularDiag_ne_zero_of_pos_of_ne_zero {d : ℕ} {D : Matrix.FullSVD d d}
    {W : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsFullSVD W)
    {m : ℕ} (hm : m ≤ d) (hm0 : 0 < m) (hW : W ≠ 0) :
    svdTopSingularDiag D m hm ≠ 0 := by
  intro hzero
  have hs0 : D.s ⟨0, Nat.lt_min.mpr ⟨lt_of_lt_of_le hm0 hm, lt_of_lt_of_le hm0 hm⟩⟩ = 0 := by
    have he := congrFun (congrFun hzero ⟨0, hm0⟩) ⟨0, hm0⟩
    simpa only [svdTopSingularDiag_apply, ↓reduceIte, Matrix.zero_apply] using he
  have hall : ∀ k : Fin (min d d), D.s k = 0 := by
    intro k
    have hle :
        D.s k ≤ D.s ⟨0, Nat.lt_min.mpr ⟨lt_of_lt_of_le hm0 hm, lt_of_lt_of_le hm0 hm⟩⟩ :=
      hD.2.2.2.1 (Nat.zero_le k.1)
    have hge : 0 ≤ D.s k := hD.2.2.1 k
    linarith
  have hsig : D.sigmaMatrix = 0 := by
    ext i j
    simp only [Matrix.FullSVD.sigmaMatrix_apply, Matrix.zero_apply]
    split_ifs
    · exact hall _
    · rfl
  have hW0 : W = 0 := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hsig, Matrix.mul_zero, Matrix.zero_mul]
  exact hW hW0

/-- Top-$m$ SVD subspace similarity score $\mathrm{sim}_m(W, X)$ between square matrices
$W, X \in \mathbb{R}^{d \times d}$ (`m ≤ d`), instantiated using `Matrix.canonicalFullSVD`
(Eqs. (24a)–(24b)). -/
noncomputable def subspaceSimilarity {d : ℕ} (W X : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (hm : m ≤ d) : ℝ :=
  let DW := Matrix.canonicalFullSVD W
  let DX := Matrix.canonicalFullSVD X
  subspaceSimilarityFromFactors
    (svdTopLeftBasis DW m hm) (svdTopSingularDiag DW m hm)
    (svdTopLeftBasis DX m hm) (svdTopSingularDiag DX m hm)

/-- Definitional expansion of `subspaceSimilarity`. -/
theorem subspaceSimilarity_def {d : ℕ} (W X : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (hm : m ≤ d) :
    subspaceSimilarity W X m hm =
      subspaceSimilarityFromFactors
        (svdTopLeftBasis (Matrix.canonicalFullSVD W) m hm)
        (svdTopSingularDiag (Matrix.canonicalFullSVD W) m hm)
        (svdTopLeftBasis (Matrix.canonicalFullSVD X) m hm)
        (svdTopSingularDiag (Matrix.canonicalFullSVD X) m hm) := by rfl

/-- `subspaceSimilarity W X m hm` is nonnegative. -/
theorem subspaceSimilarity_nonneg {d : ℕ} (W X : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (hm : m ≤ d) :
    0 ≤ subspaceSimilarity W X m hm := by
  rw [subspaceSimilarity_def]
  exact subspaceSimilarityFromFactors_nonneg _ _ _ _

/-- `subspaceSimilarity W X m hm` is at most `1`. -/
theorem subspaceSimilarity_le_one {d : ℕ} (W X : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (hm : m ≤ d) :
    subspaceSimilarity W X m hm ≤ 1 := by
  rw [subspaceSimilarity_def]
  exact subspaceSimilarityFromFactors_le_one _ _ _ _
    (transpose_svdTopLeftBasis_mul_self (Matrix.isFullSVD_canonicalFullSVD W) m hm)
    (transpose_svdTopLeftBasis_mul_self (Matrix.isFullSVD_canonicalFullSVD X) m hm)

/-- `subspaceSimilarity W X m hm` lies in `[0, 1]` (Section 5.1). -/
theorem subspaceSimilarity_mem_Icc {d : ℕ} (W X : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (hm : m ≤ d) :
    subspaceSimilarity W X m hm ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨subspaceSimilarity_nonneg W X m hm, subspaceSimilarity_le_one W X m hm⟩

/-- Symmetry of the top-$m$ SVD subspace similarity:
$\mathrm{sim}_m(W, X) = \mathrm{sim}_m(X, W)$. -/
theorem subspaceSimilarity_symm {d : ℕ} (W X : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (hm : m ≤ d) :
    subspaceSimilarity W X m hm = subspaceSimilarity X W m hm := by
  rw [subspaceSimilarity_def, subspaceSimilarity_def]
  exact subspaceSimilarityFromFactors_symm _ _ _ _

/-- Perfect self-similarity $\mathrm{sim}_m(W, W) = 1$ whenever `m > 0` and `W ≠ 0`. -/
theorem subspaceSimilarity_self {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (hm : m ≤ d) (hm0 : 0 < m) (hW : W ≠ 0) :
    subspaceSimilarity W W m hm = 1 := by
  rw [subspaceSimilarity_def]
  have hDW := Matrix.isFullSVD_canonicalFullSVD W
  exact subspaceSimilarityFromFactors_self _ _
    (transpose_svdTopLeftBasis_mul_self hDW m hm)
    (svdTopSingularDiag_ne_zero_of_pos_of_ne_zero hDW hm hm0 hW)

/-- Orthogonal top-$m$ singular subspaces yield zero similarity score. -/
theorem subspaceSimilarity_eq_zero_of_top_orthogonal {d : ℕ}
    (W X : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (hm : m ≤ d)
    (hOrth : (svdTopLeftBasis (Matrix.canonicalFullSVD W) m hm)ᵀ *
      svdTopLeftBasis (Matrix.canonicalFullSVD X) m hm = 0) :
    subspaceSimilarity W X m hm = 0 := by
  rw [subspaceSimilarity_def]
  exact subspaceSimilarityFromFactors_eq_zero_of_orthogonal _ _ _ _ hOrth

/-- For any valid full SVDs `DW` of `W` and `DX` of `X`, the top-$m$ SVD subspace similarity
score lies in `[0, 1]` (Section 5.1). -/
theorem subspaceSimilarityFromFactors_fullSVD_mem_Icc {d : ℕ}
    {DW DX : Matrix.FullSVD d d} {W X : Matrix (Fin d) (Fin d) ℝ}
    (hDW : DW.IsFullSVD W) (hDX : DX.IsFullSVD X) (m : ℕ) (hm : m ≤ d) :
    subspaceSimilarityFromFactors
        (svdTopLeftBasis DW m hm) (svdTopSingularDiag DW m hm)
        (svdTopLeftBasis DX m hm) (svdTopSingularDiag DX m hm) ∈ Set.Icc (0 : ℝ) 1 :=
  subspaceSimilarityFromFactors_mem_Icc _ _ _ _
    (transpose_svdTopLeftBasis_mul_self hDW m hm)
    (transpose_svdTopLeftBasis_mul_self hDX m hm)

/-- For any valid full SVD `DW` of a nonzero matrix `W` and `m > 0`, self-similarity equals `1`. -/
theorem subspaceSimilarityFromFactors_fullSVD_self {d : ℕ}
    {DW : Matrix.FullSVD d d} {W : Matrix (Fin d) (Fin d) ℝ}
    (hDW : DW.IsFullSVD W) {m : ℕ} (hm : m ≤ d) (hm0 : 0 < m) (hW : W ≠ 0) :
    subspaceSimilarityFromFactors
        (svdTopLeftBasis DW m hm) (svdTopSingularDiag DW m hm)
        (svdTopLeftBasis DW m hm) (svdTopSingularDiag DW m hm) = 1 :=
  subspaceSimilarityFromFactors_self _ _
    (transpose_svdTopLeftBasis_mul_self hDW m hm)
    (svdTopSingularDiag_ne_zero_of_pos_of_ne_zero hDW hm hm0 hW)

private lemma svdTop_gauge_of_isFullSVD {d : ℕ} {D₁ D₂ : Matrix.FullSVD d d}
    {W : Matrix (Fin d) (Fin d) ℝ} (h₁ : D₁.IsFullSVD W) (h₂ : D₂.IsFullSVD W)
    {m : ℕ} (hm : m ≤ d)
    (hgap : ∀ (i : Fin m) (j : Fin d), m ≤ j.1 →
      D₁.s ⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hm, lt_of_lt_of_le i.2 hm⟩⟩ ≠
        D₁.s ⟨j.1, Nat.lt_min.mpr ⟨j.2, j.2⟩⟩) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ,
      Pᵀ * P = 1 ∧
      svdTopLeftBasis D₁ m hm * P = svdTopLeftBasis D₂ m hm ∧
      Pᵀ * svdTopSingularDiag D₁ m hm * P = svdTopSingularDiag D₂ m hm := by
  let P : Matrix (Fin m) (Fin m) ℝ :=
    (svdTopLeftBasis D₁ m hm)ᵀ * svdTopLeftBasis D₂ m hm
  have hs_eq : D₁.s = D₂.s := h₁.toOrderedThinSVD.singularValues_unique h₂.toOrderedThinSVD
  have hmul_transpose : ∀ (D : Matrix.FullSVD d d) (hD : D.IsFullSVD W) (k : Fin d),
      (W * Wᵀ) *ᵥ (fun i ↦ D.U i k) =
        (D.s ⟨k.1, Nat.lt_min.mpr ⟨k.2, k.2⟩⟩ ^ 2) • (fun i ↦ D.U i k) := by
    intro D hD k
    let k' : Fin (min d d) := ⟨k.1, Nat.lt_min.mpr ⟨k.2, k.2⟩⟩
    have hk := hD.toOrderedThinSVD.1.mul_transpose_mulVec_col_U k'
    have hcol : (fun i ↦ D.toThin.U i k') = fun i ↦ D.U i k := by
      ext i
      exact congrArg (D.U i) (Fin.ext rfl)
    have hs : D.toThin.s k' = D.s k' := rfl
    simpa only [hcol, hs] using hk
  have horth_entry : ∀ a b : Fin d,
      (D₁.s ⟨a.1, Nat.lt_min.mpr ⟨a.2, a.2⟩⟩ ^ 2 -
          D₁.s ⟨b.1, Nat.lt_min.mpr ⟨b.2, b.2⟩⟩ ^ 2) *
        (D₁.Uᵀ * D₂.U) a b = 0 := by
    intro a b
    let u₁ : Fin d → ℝ := fun i ↦ D₁.U i a
    let u₂ : Fin d → ℝ := fun i ↦ D₂.U i b
    let a' : Fin (min d d) := ⟨a.1, Nat.lt_min.mpr ⟨a.2, a.2⟩⟩
    let b' : Fin (min d d) := ⟨b.1, Nat.lt_min.mpr ⟨b.2, b.2⟩⟩
    have h1 := hmul_transpose D₁ h₁ a
    have h2 : (W * Wᵀ) *ᵥ u₂ = (D₁.s b' ^ 2) • u₂ := by
      simpa only [← hs_eq] using hmul_transpose D₂ h₂ b
    have hsymm : (W * Wᵀ)ᵀ = W * Wᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hL : u₁ ⬝ᵥ ((W * Wᵀ) *ᵥ u₂) = D₁.s b' ^ 2 * (u₁ ⬝ᵥ u₂) := by
      rw [h2, dotProduct_smul, smul_eq_mul]
    have hR : u₁ ⬝ᵥ ((W * Wᵀ) *ᵥ u₂) = D₁.s a' ^ 2 * (u₁ ⬝ᵥ u₂) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, h1, smul_dotProduct,
        smul_eq_mul]
    have hdot : (D₁.Uᵀ * D₂.U) a b = u₁ ⬝ᵥ u₂ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u₁, u₂]
    rw [hdot]
    linarith
  have hM_zero : ∀ (a : Fin d) (b₀ : Fin m), m ≤ a.1 →
      (D₁.Uᵀ * D₂.U) a (Fin.castLE hm b₀) = 0 := by
    intro a b₀ ha
    let a' : Fin (min d d) := ⟨a.1, Nat.lt_min.mpr ⟨a.2, a.2⟩⟩
    let b' : Fin (min d d) :=
      ⟨b₀.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le b₀.2 hm, lt_of_lt_of_le b₀.2 hm⟩⟩
    have hne : D₁.s b' ≠ D₁.s a' := hgap b₀ a ha
    have hsq_ne : D₁.s a' ^ 2 - D₁.s b' ^ 2 ≠ 0 := by
      intro h0
      have hsq : D₁.s a' ^ 2 = D₁.s b' ^ 2 := sub_eq_zero.mp h0
      exact hne ((sq_eq_sq₀ (h₁.2.2.1 a') (h₁.2.2.1 b')).mp hsq).symm
    have he := horth_entry a (Fin.castLE hm b₀)
    have hbe : (⟨(Fin.castLE hm b₀).1,
        Nat.lt_min.mpr ⟨(Fin.castLE hm b₀).2, (Fin.castLE hm b₀).2⟩⟩ : Fin (min d d)) = b' :=
      Fin.ext rfl
    rw [hbe] at he
    exact (mul_eq_zero.mp he).resolve_left hsq_ne
  have hU_eq : svdTopLeftBasis D₁ m hm * P = svdTopLeftBasis D₂ m hm := by
    have hU₁ : D₁.U * D₁.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp h₁.1
    ext i b₀
    have hprod : D₂.U i (Fin.castLE hm b₀) =
        ∑ a : Fin d, D₁.U i a * (D₁.Uᵀ * D₂.U) a (Fin.castLE hm b₀) := by
      have h1 : (D₁.U * (D₁.Uᵀ * D₂.U)) i (Fin.castLE hm b₀) = D₂.U i (Fin.castLE hm b₀) := by
        rw [← Matrix.mul_assoc, hU₁, Matrix.one_mul]
      simpa only [Matrix.mul_apply] using h1.symm
    have hsplit :
        ∑ a : Fin d, D₁.U i a * (D₁.Uᵀ * D₂.U) a (Fin.castLE hm b₀) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ a.1 < m),
            D₁.U i a * (D₁.Uᵀ * D₂.U) a (Fin.castLE hm b₀) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
      rw [Finset.mem_filter, not_and, not_lt] at ha
      rw [hM_zero a b₀ (ha (Finset.mem_univ a)), mul_zero]
    rw [svdTopLeftBasis_apply, hprod, hsplit, Matrix.mul_apply]
    refine Finset.sum_bij (fun a₀ _ ↦ Fin.castLE hm a₀)
      (fun a₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)
      (fun a ha ↦ ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun a₀ _ ↦ by
        dsimp only [P]
        simp only [svdTopLeftBasis_apply, Matrix.mul_apply, Matrix.transpose_apply])
  have hPP : Pᵀ * P = 1 := by
    calc Pᵀ * P
        = Pᵀ * (((svdTopLeftBasis D₁ m hm)ᵀ * svdTopLeftBasis D₁ m hm) * P) := by
          rw [transpose_svdTopLeftBasis_mul_self h₁ m hm, Matrix.one_mul]
      _ = (svdTopLeftBasis D₁ m hm * P)ᵀ * (svdTopLeftBasis D₁ m hm * P) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (svdTopLeftBasis D₂ m hm)ᵀ * svdTopLeftBasis D₂ m hm := by rw [hU_eq]
      _ = 1 := transpose_svdTopLeftBasis_mul_self h₂ m hm
  have hS_comm : svdTopSingularDiag D₁ m hm * P = P * svdTopSingularDiag D₂ m hm := by
    ext a₀ b₀
    let a' : Fin (min d d) :=
      ⟨a₀.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le a₀.2 hm, lt_of_lt_of_le a₀.2 hm⟩⟩
    let b' : Fin (min d d) :=
      ⟨b₀.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le b₀.2 hm, lt_of_lt_of_le b₀.2 hm⟩⟩
    simp only [svdTopSingularDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [← hs_eq]
    by_cases hs : D₁.s a' = D₁.s b'
    · rw [hs, mul_comm]
    · have hsq_ne : D₁.s a' ^ 2 - D₁.s b' ^ 2 ≠ 0 := by
        intro h0
        have hsq : D₁.s a' ^ 2 = D₁.s b' ^ 2 := sub_eq_zero.mp h0
        exact hs ((sq_eq_sq₀ (h₁.2.2.1 a') (h₁.2.2.1 b')).mp hsq)
      have he := horth_entry (Fin.castLE hm a₀) (Fin.castLE hm b₀)
      have hae : (⟨(Fin.castLE hm a₀).1,
          Nat.lt_min.mpr ⟨(Fin.castLE hm a₀).2, (Fin.castLE hm a₀).2⟩⟩ : Fin (min d d)) = a' :=
        Fin.ext rfl
      have hbe : (⟨(Fin.castLE hm b₀).1,
          Nat.lt_min.mpr ⟨(Fin.castLE hm b₀).2, (Fin.castLE hm b₀).2⟩⟩ : Fin (min d d)) = b' :=
        Fin.ext rfl
      rw [hae, hbe] at he
      have hP0 : P a₀ b₀ = 0 := (mul_eq_zero.mp he).resolve_left hsq_ne
      rw [hP0, mul_zero, zero_mul]
  have hS_eq : Pᵀ * svdTopSingularDiag D₁ m hm * P = svdTopSingularDiag D₂ m hm := by
    rw [Matrix.mul_assoc, hS_comm, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
  exact ⟨P, hPP, hU_eq, hS_eq⟩

/-- **Arbitrary-SVD invariance under a cutoff spectral gap**: for any valid full SVDs `DW` of `W`
and `DX` of `X`, whenever there is no singular-value tie across the cutoff `m` (in particular
whenever $m = d$ or $\sigma_{m-1} > \sigma_m$), `subspaceSimilarityFromFactors` equals the
canonical `subspaceSimilarity W X m hm`. -/
theorem subspaceSimilarityFromFactors_eq_subspaceSimilarity_of_spectralGap {d : ℕ}
    {DW DX : Matrix.FullSVD d d} {W X : Matrix (Fin d) (Fin d) ℝ}
    (hDW : DW.IsFullSVD W) (hDX : DX.IsFullSVD X) {m : ℕ} (hm : m ≤ d)
    (hgapW : ∀ (i : Fin m) (j : Fin d), m ≤ j.1 →
      DW.s ⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hm, lt_of_lt_of_le i.2 hm⟩⟩ ≠
        DW.s ⟨j.1, Nat.lt_min.mpr ⟨j.2, j.2⟩⟩)
    (hgapX : ∀ (i : Fin m) (j : Fin d), m ≤ j.1 →
      DX.s ⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hm, lt_of_lt_of_le i.2 hm⟩⟩ ≠
        DX.s ⟨j.1, Nat.lt_min.mpr ⟨j.2, j.2⟩⟩) :
    subspaceSimilarityFromFactors
        (svdTopLeftBasis DW m hm) (svdTopSingularDiag DW m hm)
        (svdTopLeftBasis DX m hm) (svdTopSingularDiag DX m hm) =
      subspaceSimilarity W X m hm := by
  have hCW := Matrix.isFullSVD_canonicalFullSVD W
  have hCX := Matrix.isFullSVD_canonicalFullSVD X
  have hsW : (Matrix.canonicalFullSVD W).s = DW.s :=
    hCW.toOrderedThinSVD.singularValues_unique hDW.toOrderedThinSVD
  have hsX : (Matrix.canonicalFullSVD X).s = DX.s :=
    hCX.toOrderedThinSVD.singularValues_unique hDX.toOrderedThinSVD
  obtain ⟨PW, hPW, hUW, hSW⟩ := svdTop_gauge_of_isFullSVD hCW hDW hm
    (fun i j hj ↦ by rw [hsW]; exact hgapW i j hj)
  obtain ⟨PX, hPX, hUX, hSX⟩ := svdTop_gauge_of_isFullSVD hCX hDX hm
    (fun i j hj ↦ by rw [hsX]; exact hgapX i j hj)
  rw [← hUW, ← hSW, ← hUX, ← hSX,
    subspaceSimilarityFromFactors_gauge_invariant_both _ _ _ _ PW PX hPW hPX,
    subspaceSimilarity_def]

/-- For $m = d$, `subspaceSimilarityFromFactors` agrees unconditionally across all valid full SVDs
`DW` of `W` and `DX` of `X`. -/
theorem subspaceSimilarityFromFactors_fullSVD_eq_canonical {d : ℕ}
    {DW DX : Matrix.FullSVD d d} {W X : Matrix (Fin d) (Fin d) ℝ}
    (hDW : DW.IsFullSVD W) (hDX : DX.IsFullSVD X) :
    subspaceSimilarityFromFactors
        (svdTopLeftBasis DW d le_rfl) (svdTopSingularDiag DW d le_rfl)
        (svdTopLeftBasis DX d le_rfl) (svdTopSingularDiag DX d le_rfl) =
      subspaceSimilarity W X d le_rfl :=
  subspaceSimilarityFromFactors_eq_subspaceSimilarity_of_spectralGap hDW hDX le_rfl
    (fun _ j hj ↦ absurd hj (not_le_of_gt j.2))
    (fun _ j hj ↦ absurd hj (not_le_of_gt j.2))

/-- At full rank truncation $m = d$, `subspaceSimilarity W X d le_rfl` reduces to the basis-free
nuclear-norm formula $\|W^\top X\|_* / (\|W\|_F \|X\|_F)$. -/
theorem subspaceSimilarity_full_eq {d : ℕ} (W X : Matrix (Fin d) (Fin d) ℝ) :
    subspaceSimilarity W X d le_rfl = Matrix.nuclearNorm (Wᵀ * X) / (‖W‖ * ‖X‖) := by
  let DW := Matrix.canonicalFullSVD W
  let DX := Matrix.canonicalFullSVD X
  have hDW := Matrix.isFullSVD_canonicalFullSVD W
  have hDX := Matrix.isFullSVD_canonicalFullSVD X
  have hfac : ∀ {D : Matrix.FullSVD d d} {M : Matrix (Fin d) (Fin d) ℝ},
      D.IsFullSVD M →
      svdTopLeftBasis D d le_rfl * svdTopSingularDiag D d le_rfl = M * D.V ∧
        ‖svdTopSingularDiag D d le_rfl‖ = ‖M‖ := by
    intro D M hD
    have hU : svdTopLeftBasis D d le_rfl = D.U := by
      ext i j
      exact congrArg (D.U i) (Fin.ext rfl)
    have hS : svdTopSingularDiag D d le_rfl = D.sigmaMatrix := by
      ext i j
      rw [svdTopSingularDiag_apply, Matrix.FullSVD.sigmaMatrix_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, ↓reduceDIte]
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp only [hij, ↓reduceIte, hne, ↓reduceDIte]
    have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
    have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hD.2.1
    have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
    have hUS : svdTopLeftBasis D d le_rfl * svdTopSingularDiag D d le_rfl = M * D.V := by
      rw [hU, hS]
      calc D.U * D.sigmaMatrix
          = D.U * D.sigmaMatrix * (D.Vᵀ * D.V) := by rw [hVtV, Matrix.mul_one]
        _ = (D.U * D.sigmaMatrix * D.Vᵀ) * D.V := by simp only [Matrix.mul_assoc]
        _ = M * D.V := by rw [← Matrix.FullSVD.eval_def, ← hD.2.2.2.2]
    refine ⟨hUS, ?_⟩
    calc ‖svdTopSingularDiag D d le_rfl‖
        = ‖D.U * svdTopSingularDiag D d le_rfl‖ :=
          (frobenius_norm_isometry_mul_left hUtU _).symm
      _ = ‖svdTopLeftBasis D d le_rfl * svdTopSingularDiag D d le_rfl‖ := by rw [hU]
      _ = ‖M * D.V‖ := by rw [hUS]
      _ = ‖M‖ := frobenius_norm_mul_orthogonal_right M hVVt
  obtain ⟨hUW, hnW⟩ := hfac hDW
  obtain ⟨hUX, hnX⟩ := hfac hDX
  have hVt_orth : ((Matrix.canonicalFullSVD W).Vᵀ)ᵀ * (Matrix.canonicalFullSVD W).Vᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hDW.2.1
  have hVX_orth : ((Matrix.canonicalFullSVD X).Vᵀ)ᵀ * (Matrix.canonicalFullSVD X).Vᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hDX.2.1
  have hcouple :
      subspaceCouplingMatrix
          (svdTopLeftBasis DW d le_rfl) (svdTopSingularDiag DW d le_rfl)
          (svdTopLeftBasis DX d le_rfl) (svdTopSingularDiag DX d le_rfl) =
        (Matrix.canonicalFullSVD W).Vᵀ *
          ((Wᵀ * X) * ((Matrix.canonicalFullSVD X).Vᵀ)ᵀ) := by
    dsimp only [DW, DX] at hUW hUX ⊢
    rw [subspaceCouplingMatrix_def, hUW, hUX, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [subspaceSimilarity_def, subspaceSimilarityFromFactors_def, hcouple, hnW, hnX,
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self hVt_orth,
    Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hVX_orth]

end SVDSimilarity

/-! ### 4. Appendix E `Dist-n` n-Gram Diversity Score -/

section DistNGram

/-- Contiguous $n$-grams of a token sequence `seq`, returning `[]` if `n = 0` or
`seq.length < n`. -/
def ngrams {α : Type*} (n : ℕ) (seq : List α) : List (List α) :=
  if n = 0 ∨ seq.length < n then []
  else (List.range (seq.length + 1 - n)).map fun i ↦ (seq.drop i).take n

/-- Definitional expansion of `ngrams`. -/
theorem ngrams_def {α : Type*} (n : ℕ) (seq : List α) :
    ngrams n seq =
      if n = 0 ∨ seq.length < n then []
      else (List.range (seq.length + 1 - n)).map fun i ↦ (seq.drop i).take n := by rfl

/-- Zero-length $n$-grams yield the empty list. -/
@[simp, grind =]
theorem ngrams_zero {α : Type*} (seq : List α) : ngrams 0 seq = [] := by
  rw [ngrams_def]
  split_ifs with h
  · rfl
  · exact absurd (Or.inl rfl) h

/-- Taking $n$-grams with `n` exceeding the sequence length yields the empty list. -/
theorem ngrams_of_lt {α : Type*} {n : ℕ} {seq : List α} (h : seq.length < n) :
    ngrams n seq = [] := by
  rw [ngrams_def]
  split_ifs with hcond
  · rfl
  · exact absurd (Or.inr h) hcond

/-- `ngrams` of the empty sequence is empty for every `n`. -/
@[simp, grind =]
theorem ngrams_nil {α : Type*} (n : ℕ) : ngrams n ([] : List α) = [] := by
  rw [ngrams_def]
  split_ifs with h
  · rfl
  · simp only [List.length_nil] at h
    omega

/-- Exact length formula for `ngrams n seq`. -/
theorem length_ngrams {α : Type*} (n : ℕ) (seq : List α) :
    (ngrams n seq).length = if n = 0 ∨ seq.length < n then 0 else seq.length + 1 - n := by
  rw [ngrams_def]
  split_ifs
  · rfl
  · rw [List.length_map, List.length_range]

/-- Characterization of when `ngrams n seq` is empty. -/
theorem ngrams_eq_nil_iff {α : Type*} (n : ℕ) (seq : List α) :
    ngrams n seq = [] ↔ n = 0 ∨ seq.length < n := by
  rw [← List.length_eq_zero_iff, length_ngrams]
  split_ifs with h
  · simp only [h]
  · constructor
    · intro hlen
      omega
    · intro h'
      exact absurd h' h

/-- Every $n$-gram produced by `ngrams n seq` has exact length `n`. -/
theorem length_mem_ngrams {α : Type*} {n : ℕ} {seq g : List α} (hg : g ∈ ngrams n seq) :
    g.length = n := by
  rw [ngrams_def] at hg
  split_ifs at hg with h
  · simp only [List.not_mem_nil] at hg
  · rw [List.mem_map] at hg
    rcases hg with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rw [List.length_take, List.length_drop]
    omega

/-- Unigrams (`n = 1`) correspond to singleton lists of the sequence elements. -/
theorem ngrams_one {α : Type*} (seq : List α) : ngrams 1 seq = seq.map fun x ↦ [x] := by
  by_cases h : seq = []
  · simp [h]
  · have hlen : 0 < seq.length := List.length_pos_of_ne_nil h
    rw [ngrams_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))]
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_map, List.length_range]
      omega
    · intro i hi1 hi2
      have hi : i < seq.length := by simpa only [List.length_map] using hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.take_one, List.drop_eq_getElem_cons hi, List.head?_cons]
      rfl

/-- `Dist-n` $n$-gram diversity score (Appendix E), defined as the ratio of unique $n$-grams to
total $n$-grams in `seq` (and `0` by totalized division when `ngrams n seq = []`). -/
noncomputable def distNGramScore {α : Type*} [DecidableEq α] (n : ℕ) (seq : List α) : ℝ :=
  ((ngrams n seq).dedup.length : ℝ) / ((ngrams n seq).length : ℝ)

/-- Definitional expansion of `distNGramScore`. -/
theorem distNGramScore_def {α : Type*} [DecidableEq α] (n : ℕ) (seq : List α) :
    distNGramScore n seq =
      ((ngrams n seq).dedup.length : ℝ) / ((ngrams n seq).length : ℝ) := by rfl

/-- `distNGramScore` is nonnegative. -/
theorem distNGramScore_nonneg {α : Type*} [DecidableEq α] (n : ℕ) (seq : List α) :
    0 ≤ distNGramScore n seq := by
  rw [distNGramScore_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `distNGramScore` is at most `1`. -/
theorem distNGramScore_le_one {α : Type*} [DecidableEq α] (n : ℕ) (seq : List α) :
    distNGramScore n seq ≤ 1 := by
  rw [distNGramScore_def]
  have hsub : (ngrams n seq).dedup.length ≤ (ngrams n seq).length :=
    (List.dedup_sublist (ngrams n seq)).length_le
  by_cases hlen : (ngrams n seq).length = 0
  · simp [hlen]
  · have hpos : (0 : ℝ) < ((ngrams n seq).length : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen)
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr hsub)

/-- `distNGramScore` takes values in `[0, 1]`. -/
theorem distNGramScore_mem_Icc {α : Type*} [DecidableEq α] (n : ℕ) (seq : List α) :
    distNGramScore n seq ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨distNGramScore_nonneg n seq, distNGramScore_le_one n seq⟩

/-- When `ngrams n seq` is nonempty and duplicate-free, `distNGramScore n seq = 1`. -/
theorem distNGramScore_eq_one_of_nodup {α : Type*} [DecidableEq α] {n : ℕ} {seq : List α}
    (hne : ngrams n seq ≠ []) (hnodup : (ngrams n seq).Nodup) :
    distNGramScore n seq = 1 := by
  rw [distNGramScore_def, hnodup.dedup]
  have hlen : ((ngrams n seq).length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hne).ne'
  exact div_self hlen

/-- `Dist-1` equals `1` on any nonempty duplicate-free sequence of tokens. -/
theorem distNGramScore_one_eq_one_of_nodup {α : Type*} [DecidableEq α] {seq : List α}
    (hne : seq ≠ []) (hnodup : seq.Nodup) :
    distNGramScore 1 seq = 1 := by
  have hng_ne : ngrams 1 seq ≠ [] := by
    rw [ngrams_one]
    exact mt List.map_eq_nil_iff.mp hne
  have hng_nodup : (ngrams 1 seq).Nodup := by
    rw [ngrams_one]
    exact hnodup.map fun _ _ h ↦ (List.cons.inj h).1
  exact distNGramScore_eq_one_of_nodup hng_ne hng_nodup

/-- Empty $n$-gram list yields `distNGramScore = 0`. -/
theorem distNGramScore_zero_of_empty {α : Type*} [DecidableEq α] {n : ℕ} {seq : List α}
    (h : ngrams n seq = []) :
    distNGramScore n seq = 0 := by
  rw [distNGramScore_def, h]
  simp only [List.dedup_nil, List.length_nil, Nat.cast_zero, zero_div]

/-- `distNGramScore` vanishes on the empty sequence. -/
@[simp, grind =]
theorem distNGramScore_nil {α : Type*} [DecidableEq α] (n : ℕ) :
    distNGramScore n ([] : List α) = 0 :=
  distNGramScore_zero_of_empty (ngrams_nil n)

/-- `distNGramScore` vanishes for `n = 0`. -/
@[simp, grind =]
theorem distNGramScore_zero {α : Type*} [DecidableEq α] (seq : List α) :
    distNGramScore 0 seq = 0 :=
  distNGramScore_zero_of_empty (ngrams_zero seq)

/-- `distNGramScore` vanishes when `seq.length < n`. -/
theorem distNGramScore_eq_zero_of_lt {α : Type*} [DecidableEq α] {n : ℕ} {seq : List α}
    (h : seq.length < n) :
    distNGramScore n seq = 0 :=
  distNGramScore_zero_of_empty (ngrams_of_lt h)

end DistNGram

end Papers.arxiv_2604_19018
