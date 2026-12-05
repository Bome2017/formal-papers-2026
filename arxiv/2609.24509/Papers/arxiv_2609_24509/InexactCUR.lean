module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Thanasis, Erin Carson, "Error
   Analysis and Precision Selection for Mixed-Precision DEIM-CUR Decompositions",
   arXiv:2609.24509, https://arxiv.org/abs/2609.24509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.ModelReduction.Deim

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Inexact-SVD CUR Error Bounds and Exact DEIM Amplification

This module formalizes under standard Lean axioms the background preliminaries and inexact-SVD
DEIM-CUR approximation theory of Ioannis Thanasis and Erin Carson, *Error Analysis and Precision
Selection for Mixed-Precision DEIM-CUR Decompositions* (`arXiv:2609.24509`):

1. **Higham rounding constants and floating-point unit roundoffs**:
   $\gamma_n = n u / (1 - n u)$ (`highamGamma`), $\widetilde{\gamma}_n = c n u / (1 - c n u)$
   (`highamGammaTilde`) with domain-guarded positivity and monotonicity, and unit roundoffs
   `fp64UnitRoundoff` ($2^{-53}$), `fp32UnitRoundoff` ($2^{-24}$), `fp16UnitRoundoff` ($2^{-11}$),
   and `q52UnitRoundoff` ($2^{-3}$).
2. **CUR decomposition factors, right DEIM projector, and amplification factors**:
   selected columns $C = A Q$ (`curColMatrix`), selected rows $R = P^{\mathsf{T}} A$
   (`curRowMatrix`), Moore–Penrose core $U = C^\dagger A R^\dagger$ (`curCoreMatrix`), CUR
   approximant $C U R$ (`curApprox`), right oblique projector
   $\mathcal{Q} = Q (W^{\mathsf{T}} Q)^{-1} W^{\mathsf{T}}$ (`rightDeimProj`) with transpose
   duality $\mathcal{Q}^{\mathsf{T}} = \mathcal{P}$, and spectral amplification factors
   $\tilde{\eta}_p = \|(P^{\mathsf{T}} \widehat{V}_k)^{-1}\|_2$ (`leftAmpFactor`) and
   $\tilde{\eta}_q = \|(\widehat{W}_k^{\mathsf{T}} Q)^{-1}\|_2$ (`rightAmpFactor`).
3. **Inexact-SVD oblique, orthogonal, and CUR residual bounds**:
   spectral bounds for $A - \mathcal{P} A$, $A - A \mathcal{Q}$, $(I - C C^\dagger) A$,
   $A (I - R^\dagger R)$, and $A - C U R$ without assuming orthonormal singular-vector columns,
   specialization to greedy DEIM indices, and exact-SVD Sorensen–Embree recovery.
4. **Triangular inverse norm, pseudoinverse norm, Weyl perturbation, and exact-DEIM amplification**:
   $\|L_1^{-1}\|_2 \le 2^k / \sqrt{3}$ for entrywise-bounded unit lower-triangular matrices,
   $\|\widehat{V}_k^\dagger\|_2 = \sigma_{\min}(\widehat{V}_k)^{-1}$,
   $\sigma_{\min}(V) - \|\Delta\|_2 \le \sigma_{\min}(V + \Delta)$, and greedy DEIM amplification
   bounds $\tilde{\eta}_p \le \sqrt{m k / 3} \, 2^k / \sigma_{\min}(\widehat{V}_k)$ and
   $\tilde{\eta}_q \le \sqrt{n k / 3} \, 2^k / \sigma_{\min}(\widehat{W}_k)$.
5. **Non-degenerate intended-domain witness**:
   an explicit nonsingular $3 \times 3$ matrix $A$ with $k = 1 < \min(3, 3)$ and non-orthonormal
   inexact rank-$1$ factors jointly satisfying all hypotheses and conclusions.

## Main declarations

- `Papers.«arxiv-2609.24509».highamGamma`, `Papers.«arxiv-2609.24509».highamGammaTilde`,
  `Papers.«arxiv-2609.24509».fp64UnitRoundoff`, `Papers.«arxiv-2609.24509».fp32UnitRoundoff`,
  `Papers.«arxiv-2609.24509».fp16UnitRoundoff`, `Papers.«arxiv-2609.24509».q52UnitRoundoff`.
- `Papers.«arxiv-2609.24509».curColMatrix`, `Papers.«arxiv-2609.24509».curRowMatrix`,
  `Papers.«arxiv-2609.24509».curCoreMatrix`, `Papers.«arxiv-2609.24509».curApprox`,
  `Papers.«arxiv-2609.24509».rightDeimProj`, `Papers.«arxiv-2609.24509».leftAmpFactor`,
  `Papers.«arxiv-2609.24509».rightAmpFactor`.
- `Papers.«arxiv-2609.24509».l2_opNorm_sub_deimProj_mul_le`,
  `Papers.«arxiv-2609.24509».l2_opNorm_sub_mul_rightDeimProj_le`,
  `Papers.«arxiv-2609.24509».l2_opNorm_one_sub_curColMatrix_pinv_mul_le`,
  `Papers.«arxiv-2609.24509».l2_opNorm_mul_one_sub_pinv_curRowMatrix_le`,
  `Papers.«arxiv-2609.24509».cur_projection_residual_bounds`,
  `Papers.«arxiv-2609.24509».l2_opNorm_sub_curApprox_le`,
  `Papers.«arxiv-2609.24509».l2_opNorm_sub_curApprox_deimIndices_le`,
  `Papers.«arxiv-2609.24509».l2_opNorm_sub_curApprox_exact_svd_le`.
- `Papers.«arxiv-2609.24509».l2_opNorm_inv_unitLowerTriangular_le`,
  `Papers.«arxiv-2609.24509».l2_opNorm_pinv_eq_inv_minSingularValue`,
  `Papers.«arxiv-2609.24509».minSingularValue_sub_l2_opNorm_le_add`,
  `Papers.«arxiv-2609.24509».leftAmpFactor_deimIndices_le`,
  `Papers.«arxiv-2609.24509».rightAmpFactor_deimIndices_le`,
  `Papers.«arxiv-2609.24509».ampFactors_deimIndices_le`.
- `Papers.«arxiv-2609.24509».inexact_cur_witness_fin_three`.

## Source correspondence

- `background.tex`, Section 2.1–2.2 (lines 6, 17–22): `curColMatrix`, `curRowMatrix`,
  `curCoreMatrix`, `curApprox`, `rightDeimProj`, `l2_opNorm_sub_curApprox_exact_svd_le`.
- `background.tex`, Section 2.3 (lines 48–52) and `numexp.tex`, Table 1 (`\label{tab:precs}`,
  lines 8–26): `highamGamma`, `highamGammaTilde`, `fp64UnitRoundoff`, `fp32UnitRoundoff`,
  `fp16UnitRoundoff`, `q52UnitRoundoff`.
- `inexactSVD.tex`, Section 3 (`\label{sec:inexactSVD}`):
  - Unnumbered Lemma (lines 23–31): `l2_opNorm_sub_deimProj_mul_le`,
    `l2_opNorm_one_sub_deimProj_mul_le`.
  - Equations (3)–(5) (lines 67–83): `leftAmpFactor`, `rightAmpFactor`,
    `l2_opNorm_sub_mul_rightDeimProj_le`, `l2_opNorm_mul_one_sub_rightDeimProj_le`.
  - Lemma 3.2 (`\label{lem:CR}`, lines 88–97): `l2_opNorm_one_sub_curColMatrix_pinv_mul_le`,
    `l2_opNorm_mul_one_sub_pinv_curRowMatrix_le`, `cur_projection_residual_bounds`.
  - Theorem 3.3 (`\label{thm:main}`, lines 104–118): `l2_opNorm_sub_curApprox_le`,
    `l2_opNorm_sub_curApprox_deimIndices_le`.
  - Remark 3.4 (`\label{rem:recovery}`, lines 123–128): `l2_opNorm_eq_one_of_isUnitaryCols`,
    `l2_opNorm_sub_curApprox_exact_svd_le`.
  - Lemma 3.5 (`\label{lemma_eta_exact_DEIM}`, lines 135–165):
    `l2_opNorm_inv_unitLowerTriangular_le`, `l2_opNorm_pinv_eq_inv_minSingularValue`,
    `leftAmpFactor_deimIndices_le`, `rightAmpFactor_deimIndices_le`, `ampFactors_deimIndices_le`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2609_24509

/-! ### 1. Higham Rounding Constants and Precision Unit Roundoffs -/

section RoundingConstants

/-- Higham's rounding-error constant $\gamma_n(u) = \frac{n u}{1 - n u}$ for $n \in \mathbb{N}$ and
unit roundoff $u \in \mathbb{R}$ under $n u < 1$. -/
noncomputable def highamGamma (n : ℕ) (u : ℝ) : ℝ := (n : ℝ) * u / (1 - (n : ℝ) * u)

/-- Unfolded definition of `highamGamma`. -/
theorem highamGamma_def (n : ℕ) (u : ℝ) :
    highamGamma n u = (n : ℝ) * u / (1 - (n : ℝ) * u) := by rfl

@[simp, grind =] theorem highamGamma_zero_left (u : ℝ) : highamGamma 0 u = 0 := by
  simp [highamGamma_def]

@[simp, grind =] theorem highamGamma_zero_right (n : ℕ) : highamGamma n 0 = 0 := by
  simp [highamGamma_def]

/-- Nonnegativity of `highamGamma n u` when $0 \le u$ and $n u < 1$. -/
theorem highamGamma_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    0 ≤ highamGamma n u := by
  rw [highamGamma_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) hu) (sub_nonneg.mpr hnu.le)

/-- Strict positivity of `highamGamma n u` when $0 < n$, $0 < u$, and $n u < 1$. -/
theorem highamGamma_pos {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) (hnu : (n : ℝ) * u < 1) :
    0 < highamGamma n u := by
  rw [highamGamma_def]
  exact div_pos (mul_pos (Nat.cast_pos.mpr hn) hu) (sub_pos.mpr hnu)

/-- Lower bound $n u \le \gamma_n(u)$ whenever $0 \le u$ and $n u < 1$. -/
theorem le_highamGamma (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    (n : ℝ) * u ≤ highamGamma n u := by
  rw [highamGamma_def, le_div_iff₀ (sub_pos.mpr hnu)]
  have h0 : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu
  nlinarith

/-- Monotonicity of `highamGamma` in the operation count $n$ when $0 \le u$ and $n u < 1$. -/
theorem highamGamma_mono_nat {m n : ℕ} (hmn : m ≤ n) {u : ℝ} (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u < 1) : highamGamma m u ≤ highamGamma n u := by
  have hle : (m : ℝ) * u ≤ (n : ℝ) * u := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hu
  have hmu : (m : ℝ) * u < 1 := lt_of_le_of_lt hle hnu
  rw [highamGamma_def, highamGamma_def, div_le_div_iff₀ (sub_pos.mpr hmu) (sub_pos.mpr hnu)]
  nlinarith

/-- Scaled Higham rounding constant $\widetilde{\gamma}_n(u) = \frac{c n u}{1 - c n u}$. -/
noncomputable def highamGammaTilde (c n : ℕ) (u : ℝ) : ℝ := highamGamma (c * n) u

/-- Unfolded definition of `highamGammaTilde`. -/
theorem highamGammaTilde_def (c n : ℕ) (u : ℝ) :
    highamGammaTilde c n u = highamGamma (c * n) u := by rfl

/-- Explicit rational formula for `highamGammaTilde`. -/
theorem highamGammaTilde_eq_div (c n : ℕ) (u : ℝ) :
    highamGammaTilde c n u = (c : ℝ) * (n : ℝ) * u / (1 - (c : ℝ) * (n : ℝ) * u) := by
  simp [highamGammaTilde_def, highamGamma_def, Nat.cast_mul, mul_assoc]

@[simp, grind =] theorem highamGammaTilde_zero_left (n : ℕ) (u : ℝ) :
    highamGammaTilde 0 n u = 0 := by simp [highamGammaTilde_def]

@[simp, grind =] theorem highamGammaTilde_zero_middle (c : ℕ) (u : ℝ) :
    highamGammaTilde c 0 u = 0 := by simp [highamGammaTilde_def]

@[simp, grind =] theorem highamGammaTilde_zero_right (c n : ℕ) :
    highamGammaTilde c n 0 = 0 := by simp [highamGammaTilde_def]

/-- Nonnegativity of `highamGammaTilde c n u` when $0 \le u$ and $(c n) u < 1$. -/
theorem highamGammaTilde_nonneg (c n : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hcnu : ((c * n : ℕ) : ℝ) * u < 1) : 0 ≤ highamGammaTilde c n u :=
  highamGamma_nonneg (c * n) hu hcnu

/-- Monotonicity of `highamGammaTilde c n u` in the dimension parameter $n$. -/
theorem highamGammaTilde_mono_right {c k n : ℕ} (hkn : k ≤ n) {u : ℝ} (hu : 0 ≤ u)
    (hcnu : ((c * n : ℕ) : ℝ) * u < 1) :
    highamGammaTilde c k u ≤ highamGammaTilde c n u :=
  highamGamma_mono_nat (Nat.mul_le_mul_left c hkn) hu hcnu

/-- IEEE 754 binary64 (`fp64`, 52 explicit significand bits) unit roundoff $u = 2^{-53}$. -/
noncomputable def fp64UnitRoundoff : ℝ := (2 : ℝ) ^ (-53 : ℤ)
/-- Unfolded definition of `fp64UnitRoundoff`. -/
theorem fp64UnitRoundoff_def : fp64UnitRoundoff = (2 : ℝ) ^ (-53 : ℤ) := by rfl

/-- IEEE 754 binary32 (`fp32`, 23 explicit significand bits) unit roundoff $u = 2^{-24}$. -/
noncomputable def fp32UnitRoundoff : ℝ := (2 : ℝ) ^ (-24 : ℤ)
/-- Unfolded definition of `fp32UnitRoundoff`. -/
theorem fp32UnitRoundoff_def : fp32UnitRoundoff = (2 : ℝ) ^ (-24 : ℤ) := by rfl

/-- IEEE 754 binary16 (`fp16`, 10 explicit significand bits) unit roundoff $u = 2^{-11}$. -/
noncomputable def fp16UnitRoundoff : ℝ := (2 : ℝ) ^ (-11 : ℤ)
/-- Unfolded definition of `fp16UnitRoundoff`. -/
theorem fp16UnitRoundoff_def : fp16UnitRoundoff = (2 : ℝ) ^ (-11 : ℤ) := by rfl

/-- Quarter-precision `q52` (`fp8` with 5 exponent bits and 2 explicit significand bits) unit
roundoff $u = 2^{-3}$. -/
noncomputable def q52UnitRoundoff : ℝ := (2 : ℝ) ^ (-3 : ℤ)
/-- Unfolded definition of `q52UnitRoundoff`. -/
theorem q52UnitRoundoff_def : q52UnitRoundoff = (2 : ℝ) ^ (-3 : ℤ) := by rfl

/-- Strict positivity and strict precision ordering
$0 < u_{\mathrm{fp64}} < u_{\mathrm{fp32}} < u_{\mathrm{fp16}} < u_{\mathrm{q52}} < 1$. -/
theorem unitRoundoff_pos_and_strict_chain :
    0 < fp64UnitRoundoff ∧ fp64UnitRoundoff < fp32UnitRoundoff ∧
      fp32UnitRoundoff < fp16UnitRoundoff ∧ fp16UnitRoundoff < q52UnitRoundoff ∧
      q52UnitRoundoff < 1 := by
  rw [fp64UnitRoundoff_def, fp32UnitRoundoff_def, fp16UnitRoundoff_def, q52UnitRoundoff_def]
  norm_num

theorem fp64UnitRoundoff_pos : 0 < fp64UnitRoundoff := unitRoundoff_pos_and_strict_chain.1
theorem fp32UnitRoundoff_pos : 0 < fp32UnitRoundoff :=
  fp64UnitRoundoff_pos.trans unitRoundoff_pos_and_strict_chain.2.1
theorem fp16UnitRoundoff_pos : 0 < fp16UnitRoundoff :=
  fp32UnitRoundoff_pos.trans unitRoundoff_pos_and_strict_chain.2.2.1
theorem q52UnitRoundoff_pos : 0 < q52UnitRoundoff :=
  fp16UnitRoundoff_pos.trans unitRoundoff_pos_and_strict_chain.2.2.2.1

end RoundingConstants

/-! ### 2. CUR Factors, Right DEIM Projector, and Amplification Factors -/

section CURDefinitions

variable {m n r₁ r₂ r : Type*}

private lemma isUnit_transpose_mul_comm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {X Y : Matrix α β ℝ} (h : IsUnit (Xᵀ * Y)) : IsUnit (Yᵀ * X) := by
  have htr : (Xᵀ * Y)ᵀ = Yᵀ * X := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.isUnit_iff_isUnit_det, ← htr, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

/-- Selected column factor $C = A Q = A I(:, q)$ of a CUR decomposition. -/
def curColMatrix [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (q : r → n) : Matrix m r ℝ :=
  A * Matrix.deimSelectionMatrix q

/-- Unfolded definition of `curColMatrix`. -/
theorem curColMatrix_def [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (q : r → n) :
    curColMatrix A q = A * Matrix.deimSelectionMatrix q := by rfl

@[simp, grind =] theorem curColMatrix_apply [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (q : r → n) (i : m) (j : r) : curColMatrix A q i j = A i (q j) := by
  simp [curColMatrix_def, Matrix.mul_apply, Matrix.deimSelectionMatrix_apply]

/-- Selected row factor $R = P^{\mathsf{T}} A = A(p, :)$ of a CUR decomposition. -/
def curRowMatrix [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (p : r → m) : Matrix r n ℝ :=
  (Matrix.deimSelectionMatrix p)ᵀ * A

/-- Unfolded definition of `curRowMatrix`. -/
theorem curRowMatrix_def [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (p : r → m) :
    curRowMatrix A p = (Matrix.deimSelectionMatrix p)ᵀ * A := by rfl

@[simp, grind =] theorem curRowMatrix_apply [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (p : r → m) (i : r) (j : n) : curRowMatrix A p i j = A (p i) j := by
  simp [curRowMatrix_def, Matrix.mul_apply, Matrix.deimSelectionMatrix_apply]

/-- Transpose duality $(A Q)^{\mathsf{T}} = Q^{\mathsf{T}} A^{\mathsf{T}}$. -/
theorem curColMatrix_transpose [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (q : r → n) :
    (curColMatrix A q)ᵀ = curRowMatrix Aᵀ q := by
  rw [curColMatrix_def, curRowMatrix_def, Matrix.transpose_mul]

/-- Transpose duality $(P^{\mathsf{T}} A)^{\mathsf{T}} = A^{\mathsf{T}} P$. -/
theorem curRowMatrix_transpose [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (p : r → m) :
    (curRowMatrix A p)ᵀ = curColMatrix Aᵀ p := by
  rw [curRowMatrix_def, curColMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Moore–Penrose core matrix $U = C^\dagger A R^\dagger$ of a CUR decomposition. -/
noncomputable def curCoreMatrix [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r₁] [Fintype r₂] (A : Matrix m n ℝ) (p : r₁ → m) (q : r₂ → n) : Matrix r₂ r₁ ℝ :=
  (curColMatrix A q).pinv * A * (curRowMatrix A p).pinv

/-- Unfolded definition of `curCoreMatrix`. -/
theorem curCoreMatrix_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r₁] [Fintype r₂] (A : Matrix m n ℝ) (p : r₁ → m) (q : r₂ → n) :
    curCoreMatrix A p q = (curColMatrix A q).pinv * A * (curRowMatrix A p).pinv := by rfl

/-- Full CUR matrix approximation $C U R = (A Q) (C^\dagger A R^\dagger) (P^{\mathsf{T}} A)$. -/
noncomputable def curApprox [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r₁] [Fintype r₂] (A : Matrix m n ℝ) (p : r₁ → m) (q : r₂ → n) : Matrix m n ℝ :=
  curColMatrix A q * curCoreMatrix A p q * curRowMatrix A p

/-- Unfolded definition of `curApprox`. -/
theorem curApprox_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r₁] [Fintype r₂] (A : Matrix m n ℝ) (p : r₁ → m) (q : r₂ → n) :
    curApprox A p q = curColMatrix A q * curCoreMatrix A p q * curRowMatrix A p := by rfl

/-- Two-sided orthogonal-projector form $C U R = (C C^\dagger) A (R^\dagger R)$ of `curApprox`. -/
theorem curApprox_eq_mul_pinv [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r₁] [Fintype r₂] (A : Matrix m n ℝ) (p : r₁ → m) (q : r₂ → n) :
    curApprox A p q =
      (curColMatrix A q * (curColMatrix A q).pinv) * A *
        ((curRowMatrix A p).pinv * curRowMatrix A p) := by
  simp only [curApprox_def, curCoreMatrix_def, Matrix.mul_assoc]

/-- Right interpolatory DEIM projector $\mathcal{Q} = Q (W^{\mathsf{T}} Q)^{-1} W^{\mathsf{T}}$. -/
noncomputable def rightDeimProj [Fintype n] [Fintype r] [DecidableEq r]
    (W Q : Matrix n r ℝ) : Matrix n n ℝ := Q * (Wᵀ * Q)⁻¹ * Wᵀ

/-- Unfolded definition of `rightDeimProj`. -/
theorem rightDeimProj_def [Fintype n] [Fintype r] [DecidableEq r] (W Q : Matrix n r ℝ) :
    rightDeimProj W Q = Q * (Wᵀ * Q)⁻¹ * Wᵀ := by rfl

/-- Exact transpose duality $(\mathcal{Q}_{W, Q})^{\mathsf{T}} = \mathcal{P}_{W, Q}$. -/
@[simp, grind =] theorem rightDeimProj_transpose_eq_deimProj [Fintype n] [Fintype r] [DecidableEq r]
    (W Q : Matrix n r ℝ) : (rightDeimProj W Q)ᵀ = Matrix.deimProj W Q := by
  rw [rightDeimProj_def, Matrix.deimProj_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Exact transpose duality $(\mathcal{P}_{V, E})^{\mathsf{T}} = \mathcal{Q}_{V, E}$. -/
@[simp, grind =] theorem deimProj_transpose_eq_rightDeimProj [Fintype m] [Fintype r] [DecidableEq r]
    (V E : Matrix m r ℝ) : (Matrix.deimProj V E)ᵀ = rightDeimProj V E := by
  rw [← rightDeimProj_transpose_eq_deimProj, Matrix.transpose_transpose]

/-- Idempotence $\mathcal{Q}^2 = \mathcal{Q}$ when $W^{\mathsf{T}} Q$ is invertible. -/
theorem rightDeimProj_mul_self [Fintype n] [Fintype r] [DecidableEq r]
    {W Q : Matrix n r ℝ} (hInv : IsUnit (Wᵀ * Q)) :
    rightDeimProj W Q * rightDeimProj W Q = rightDeimProj W Q := by
  have h := congrArg Matrix.transpose (Matrix.deimProj_mul_self (isUnit_transpose_mul_comm hInv))
  simpa only [Matrix.transpose_mul, deimProj_transpose_eq_rightDeimProj] using h

/-- Right invariance $\mathcal{Q} Q = Q$ when $W^{\mathsf{T}} Q$ is invertible. -/
theorem rightDeimProj_mul_right [Fintype n] [Fintype r] [DecidableEq r]
    {W Q : Matrix n r ℝ} (hInv : IsUnit (Wᵀ * Q)) : rightDeimProj W Q * Q = Q := by
  have h :=
    congrArg Matrix.transpose (Matrix.transpose_mul_deimProj (isUnit_transpose_mul_comm hInv))
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
    deimProj_transpose_eq_rightDeimProj] using h

/-- Left row-space exactness $W^{\mathsf{T}} \mathcal{Q} = W^{\mathsf{T}}$ when $W^{\mathsf{T}} Q$
is invertible. -/
theorem transpose_mul_rightDeimProj [Fintype n] [Fintype r] [DecidableEq r]
    {W Q : Matrix n r ℝ} (hInv : IsUnit (Wᵀ * Q)) : Wᵀ * rightDeimProj W Q = Wᵀ := by
  have h := congrArg Matrix.transpose (Matrix.deimProj_mul_left (isUnit_transpose_mul_comm hInv))
  simpa only [Matrix.transpose_mul, deimProj_transpose_eq_rightDeimProj] using h

/-- Left DEIM spectral amplification factor $\tilde{\eta}_p = \|(P^{\mathsf{T}} V)^{-1}\|_2$. -/
noncomputable def leftAmpFactor [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    (V : Matrix m r ℝ) (p : r → m) : ℝ := ‖((Matrix.deimSelectionMatrix p)ᵀ * V)⁻¹‖

/-- Unfolded definition of `leftAmpFactor`. -/
theorem leftAmpFactor_def [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    (V : Matrix m r ℝ) (p : r → m) :
    leftAmpFactor V p = ‖((Matrix.deimSelectionMatrix p)ᵀ * V)⁻¹‖ := by rfl

theorem leftAmpFactor_nonneg [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    (V : Matrix m r ℝ) (p : r → m) : 0 ≤ leftAmpFactor V p := norm_nonneg _

/-- Right DEIM spectral amplification factor $\tilde{\eta}_q = \|(W^{\mathsf{T}} Q)^{-1}\|_2$. -/
noncomputable def rightAmpFactor [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (W : Matrix n r ℝ) (q : r → n) : ℝ := ‖(Wᵀ * Matrix.deimSelectionMatrix q)⁻¹‖

/-- Unfolded definition of `rightAmpFactor`. -/
theorem rightAmpFactor_def [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (W : Matrix n r ℝ) (q : r → n) :
    rightAmpFactor W q = ‖(Wᵀ * Matrix.deimSelectionMatrix q)⁻¹‖ := by rfl

theorem rightAmpFactor_nonneg [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (W : Matrix n r ℝ) (q : r → n) : 0 ≤ rightAmpFactor W q := norm_nonneg _

/-- Transpose symmetry relating `rightAmpFactor` and `leftAmpFactor`:
$\|(W^{\mathsf{T}} Q)^{-1}\|_2 = \|(Q^{\mathsf{T}} W)^{-1}\|_2$. -/
theorem rightAmpFactor_eq_leftAmpFactor [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (W : Matrix n r ℝ) (q : r → n) : rightAmpFactor W q = leftAmpFactor W q := by
  rw [rightAmpFactor_def, leftAmpFactor_def, ← Matrix.l2_opNorm_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]

end CURDefinitions

/-! ### 3. Inexact-SVD Oblique, Orthogonal, and CUR Error Bounds -/

section InexactSVDBounds

private lemma qOpNorm_one_eq_l2_opNorm {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) : Matrix.qOpNorm (1 : Matrix m m ℝ) M = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · refine Matrix.qOpNorm_le_of_forall_le (norm_nonneg M) fun x ↦ ?_
    rw [Matrix.qNorm_eq_weightedNorm, Matrix.weightedNorm_one, Matrix.qNorm_eq_weightedNorm,
      Matrix.weightedNorm_one]
    exact Matrix.norm_toEuclideanLin_le M (WithLp.toLp 2 x)
  · refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le
      (Matrix.qOpNorm_nonneg (1 : Matrix m m ℝ) M) fun y ↦ ?_
    have h := Matrix.qNorm_mulVec_le_qOpNorm (Matrix.PosDef.one (n := m) (R := ℝ)) M y.ofLp
    rw [Matrix.qNorm_eq_weightedNorm, Matrix.weightedNorm_one, Matrix.qNorm_eq_weightedNorm,
      Matrix.weightedNorm_one] at h
    exact h

private lemma l2_opNorm_le_one_of_isHermitian_idempotent {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hH : P.IsHermitian) (hIdem : P * P = P) : ‖P‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
  rw [one_mul]
  by_cases hx0 : ‖P.toEuclideanLin x‖ = 0
  · rw [hx0]; exact norm_nonneg x
  · have hpos : 0 < ‖P.toEuclideanLin x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have hsq : ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ * ‖P.toEuclideanLin x‖ := by
      calc ‖P.toEuclideanLin x‖ ^ 2
          = ⟪P.toEuclideanLin x, (1 : Matrix m m ℝ).toEuclideanLin (P.toEuclideanLin x)⟫_ℝ := by
            rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
              real_inner_self_eq_norm_sq]
        _ = ⟪x, (Pᴴ * (1 : Matrix m m ℝ) * P).toEuclideanLin x⟫_ℝ :=
            Matrix.inner_toEuclideanLin_toEuclideanLin P (1 : Matrix m m ℝ) x
        _ = ⟪x, P.toEuclideanLin x⟫_ℝ := by rw [Matrix.mul_one, hH.eq, hIdem]
        _ ≤ ‖x‖ * ‖P.toEuclideanLin x‖ := real_inner_le_norm x (P.toEuclideanLin x)
    nlinarith

private lemma l2_opNorm_mul_pinv_le_one {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r]
    (X : Matrix m r ℝ) : ‖X * X.pinv‖ ≤ 1 :=
  l2_opNorm_le_one_of_isHermitian_idempotent (Matrix.isHermitian_mul_pinv X)
    (by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self])

private lemma l2_opNorm_one_sub_mul_pinv_le_one {m r : Type*} [Fintype m] [DecidableEq m]
    [Fintype r] (X : Matrix m r ℝ) : ‖(1 : Matrix m m ℝ) - X * X.pinv‖ ≤ 1 := by
  refine l2_opNorm_le_one_of_isHermitian_idempotent
    (Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_pinv X)) ?_
  calc ((1 : Matrix m m ℝ) - X * X.pinv) * (1 - X * X.pinv)
      = 1 - X * X.pinv - X * X.pinv + (X * X.pinv * X) * X.pinv := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        abel
    _ = 1 - X * X.pinv := by rw [Matrix.mul_pinv_mul_self]; abel

private lemma l2_opNorm_one_sub_pinv_mul_le_one {r n : Type*} [Fintype r] [Fintype n]
    [DecidableEq n] (R : Matrix r n ℝ) : ‖(1 : Matrix n n ℝ) - R.pinv * R‖ ≤ 1 := by
  refine l2_opNorm_le_one_of_isHermitian_idempotent
    (Matrix.isHermitian_one.sub (Matrix.isHermitian_pinv_mul R)) ?_
  calc ((1 : Matrix n n ℝ) - R.pinv * R) * (1 - R.pinv * R)
      = 1 - R.pinv * R - R.pinv * R + R.pinv * (R * R.pinv * R) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        abel
    _ = 1 - R.pinv * R := by rw [Matrix.mul_pinv_mul_self]; abel

/-- Invertibility of $P^{\mathsf{T}} V$ forces the selected index map `p : r → m` to be
injective. -/
theorem injective_of_isUnit_transpose_deimSelectionMatrix_mul
    {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {V : Matrix m r ℝ} {p : r → m}
    (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * V)) : Function.Injective p := by
  intro a b hpab
  by_contra hab
  have hrow : (((Matrix.deimSelectionMatrix p)ᵀ * V) a) =
      (((Matrix.deimSelectionMatrix p)ᵀ * V) b) := by
    ext j; simp [Matrix.transpose_deimSelectionMatrix_mul, hpab]
  exact not_isUnit_zero
    (Matrix.det_zero_of_row_eq hab hrow ▸ (Matrix.isUnit_iff_isUnit_det _).mp hInv)

private lemma l2_opNorm_transpose_deimSelectionMatrix_le_one
    {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r]
    {p : r → m} (hp : Function.Injective p) : ‖(Matrix.deimSelectionMatrix p)ᵀ‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [dotProduct, Real.norm_eq_abs, pow_two] using
    Matrix.deimSelectionMatrix_dotProduct_le hp x.ofLp

private lemma l2_opNorm_mul_transpose_deimSelectionMatrix
    {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    (B : Matrix m r ℝ) {p : r → m} (hp : Function.Injective p) :
    ‖B * (Matrix.deimSelectionMatrix p)ᵀ‖ = ‖B‖ := by
  let E := Matrix.deimSelectionMatrix p
  have hEt : ‖Eᵀ‖ ≤ 1 := l2_opNorm_transpose_deimSelectionMatrix_le_one hp
  have hE : ‖E‖ ≤ 1 := by rw [← Matrix.l2_opNorm_transpose]; exact hEt
  refine le_antisymm
    ((Matrix.l2_opNorm_mul B Eᵀ).trans (mul_le_of_le_one_right (norm_nonneg B) hEt)) ?_
  have hBE : (B * Eᵀ) * E = B := by
    rw [Matrix.mul_assoc, Matrix.deimSelectionMatrix_transpose_mul_self hp, Matrix.mul_one]
  calc ‖B‖ = ‖(B * Eᵀ) * E‖ := by rw [hBE]
    _ ≤ ‖B * Eᵀ‖ * ‖E‖ := Matrix.l2_opNorm_mul (B * Eᵀ) E
    _ ≤ ‖B * Eᵀ‖ := mul_le_of_le_one_right (norm_nonneg _) hE

/-- Spectral-norm bound $\|I - \mathcal{P}\|_2 \le \|V\|_2 \, \tilde{\eta}_p$ for a left DEIM
oblique projector on a nonempty index set without assuming orthonormal columns. -/
theorem l2_opNorm_one_sub_deimProj_le_mul_leftAmpFactor
    {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] [Nonempty r]
    {V : Matrix m r ℝ} {p : r → m}
    (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * V)) :
    ‖(1 : Matrix m m ℝ) - Matrix.deimProj V (Matrix.deimSelectionMatrix p)‖ ≤
      ‖V‖ * leftAmpFactor V p := by
  have hp : Function.Injective p := injective_of_isUnit_transpose_deimSelectionMatrix_mul hInv
  have hSzyld : ‖(1 : Matrix m m ℝ) - Matrix.deimProj V (Matrix.deimSelectionMatrix p)‖ ≤
      ‖Matrix.deimProj V (Matrix.deimSelectionMatrix p)‖ := by
    rw [← qOpNorm_one_eq_l2_opNorm, ← qOpNorm_one_eq_l2_opNorm]
    exact Matrix.qOpNorm_one_sub_deimProj_le_qOpNorm_deimProj
      (Matrix.PosDef.one (n := m) (R := ℝ)) hInv
  calc ‖(1 : Matrix m m ℝ) - Matrix.deimProj V (Matrix.deimSelectionMatrix p)‖
      ≤ ‖Matrix.deimProj V (Matrix.deimSelectionMatrix p)‖ := hSzyld
    _ = ‖V * ((Matrix.deimSelectionMatrix p)ᵀ * V)⁻¹‖ := by
        rw [Matrix.deimProj_def, l2_opNorm_mul_transpose_deimSelectionMatrix _ hp]
    _ ≤ ‖V‖ * leftAmpFactor V p := Matrix.l2_opNorm_mul V ((Matrix.deimSelectionMatrix p)ᵀ * V)⁻¹

private lemma l2_opNorm_one_sub_mul_pinv_mul_le
    {m n r : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix m n ℝ) (Vhat : Matrix m r ℝ) (Shat : Matrix r r ℝ) (What : Matrix n r ℝ) :
    ‖((1 : Matrix m m ℝ) - Vhat * Vhat.pinv) * A‖ ≤ ‖A - Vhat * Shat * Whatᵀ‖ := by
  have hvanish : ((1 : Matrix m m ℝ) - Vhat * Vhat.pinv) * (Vhat * Shat * Whatᵀ) = 0 := by
    calc ((1 : Matrix m m ℝ) - Vhat * Vhat.pinv) * (Vhat * Shat * Whatᵀ)
        = ((1 : Matrix m m ℝ) * Vhat - Vhat * Vhat.pinv * Vhat) * (Shat * Whatᵀ) := by
          simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  have heq : ((1 : Matrix m m ℝ) - Vhat * Vhat.pinv) * A =
      ((1 : Matrix m m ℝ) - Vhat * Vhat.pinv) * (A - Vhat * Shat * Whatᵀ) := by
    rw [Matrix.mul_sub, hvanish, sub_zero]
  rw [heq]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_one_sub_mul_pinv_le_one Vhat))

/-- **Left inexact-SVD DEIM oblique-projector error bound**: if $\widehat{A}_k = \widehat{V}_k
\widehat{S}_k \widehat{W}_k^{\mathsf{T}}$ satisfies $\|A - \widehat{A}_k\|_2 \le \theta
\sigma_{k+1}(A) + \varphi$ with $1 \le k$ and invertible $P^{\mathsf{T}} \widehat{V}_k$, then
$\|A - \mathcal{P} A\|_2 \le \|\widehat{V}_k\|_2 \|(P^{\mathsf{T}} \widehat{V}_k)^{-1}\|_2
(\theta \sigma_{k+1}(A) + \varphi)$. -/
theorem l2_opNorm_sub_deimProj_mul_le
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix m n ℝ)
    (Vhat : Matrix m (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ) (What : Matrix n (Fin k) ℝ)
    (p : Fin k → m) {θ φ : ℝ}
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ)
    (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * Vhat)) :
    ‖A - Matrix.deimProj Vhat (Matrix.deimSelectionMatrix p) * A‖ ≤
      ‖Vhat‖ * leftAmpFactor Vhat p * (θ * (Matrix.toEuclideanLin A).singularValues k + φ) := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let P_proj := Matrix.deimProj Vhat (Matrix.deimSelectionMatrix p)
  have hfac : A - P_proj * A = (1 - P_proj) * (((1 : Matrix m m ℝ) - Vhat * Vhat.pinv) * A) := by
    have hPV : P_proj * Vhat = Vhat := Matrix.deimProj_mul_left hInv
    calc A - P_proj * A = (1 - P_proj) * A := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (1 - P_proj) * A - (Vhat - P_proj * Vhat) * (Vhat.pinv * A) := by
          rw [hPV, sub_self, Matrix.zero_mul, sub_zero]
      _ = (1 - P_proj) * (((1 : Matrix m m ℝ) - Vhat * Vhat.pinv) * A) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
  rw [hfac]
  exact (Matrix.l2_opNorm_mul _ _).trans <|
    (mul_le_mul_of_nonneg_right (l2_opNorm_one_sub_deimProj_le_mul_leftAmpFactor hInv)
      (norm_nonneg _)).trans <|
      mul_le_mul_of_nonneg_left ((l2_opNorm_one_sub_mul_pinv_mul_le A Vhat Shat What).trans hSVD)
        (mul_nonneg (norm_nonneg Vhat) (leftAmpFactor_nonneg Vhat p))

/-- Factored $(I - \mathcal{P}) A$ form of `l2_opNorm_sub_deimProj_mul_le`. -/
theorem l2_opNorm_one_sub_deimProj_mul_le
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix m n ℝ)
    (Vhat : Matrix m (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ) (What : Matrix n (Fin k) ℝ)
    (p : Fin k → m) {θ φ : ℝ}
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ)
    (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * Vhat)) :
    ‖((1 : Matrix m m ℝ) - Matrix.deimProj Vhat (Matrix.deimSelectionMatrix p)) * A‖ ≤
      ‖Vhat‖ * leftAmpFactor Vhat p * (θ * (Matrix.toEuclideanLin A).singularValues k + φ) := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  exact l2_opNorm_sub_deimProj_mul_le hk A Vhat Shat What p hSVD hInv

private lemma singularValues_transpose_eq
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) :
    (Matrix.toEuclideanLin Aᵀ).singularValues k = (Matrix.toEuclideanLin A).singularValues k := by
  have htr : Aᵀ = Aᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial (A := A)).symm
  rw [htr, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- **Right inexact-SVD DEIM oblique-projector error bound**: under the inexact-SVD bound with
$1 \le k$ and invertible $\widehat{W}_k^{\mathsf{T}} Q$,
$\|A - A \mathcal{Q}\|_2 \le \|\widehat{W}_k\|_2 \, \tilde{\eta}_q \,
(\theta \sigma_{k+1}(A) + \varphi)$. -/
theorem l2_opNorm_sub_mul_rightDeimProj_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix m n ℝ)
    (Vhat : Matrix m (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ) (What : Matrix n (Fin k) ℝ)
    (q : Fin k → n) {θ φ : ℝ}
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ)
    (hInvQ : IsUnit (Whatᵀ * Matrix.deimSelectionMatrix q)) :
    ‖A - A * rightDeimProj What (Matrix.deimSelectionMatrix q)‖ ≤
      ‖What‖ * rightAmpFactor What q * (θ * (Matrix.toEuclideanLin A).singularValues k + φ) := by
  classical
  have hSVDT :
      ‖Aᵀ - What * Shatᵀ * Vhatᵀ‖ ≤ θ * (Matrix.toEuclideanLin Aᵀ).singularValues k + φ := by
    have htr : (A - Vhat * Shat * Whatᵀ)ᵀ = Aᵀ - What * Shatᵀ * Vhatᵀ := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    rw [← htr, Matrix.l2_opNorm_transpose, singularValues_transpose_eq]
    exact hSVD
  have hleft := l2_opNorm_sub_deimProj_mul_le hk Aᵀ What Shatᵀ Vhat q hSVDT
    (isUnit_transpose_mul_comm hInvQ)
  have hgoal_tr : (A - A * rightDeimProj What (Matrix.deimSelectionMatrix q))ᵀ =
      Aᵀ - Matrix.deimProj What (Matrix.deimSelectionMatrix q) * Aᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, rightDeimProj_transpose_eq_deimProj]
  rw [← Matrix.l2_opNorm_transpose, hgoal_tr, rightAmpFactor_eq_leftAmpFactor]
  simpa only [singularValues_transpose_eq] using hleft

/-- Factored $A (I - \mathcal{Q})$ form of `l2_opNorm_sub_mul_rightDeimProj_le`. -/
theorem l2_opNorm_mul_one_sub_rightDeimProj_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix m n ℝ)
    (Vhat : Matrix m (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ) (What : Matrix n (Fin k) ℝ)
    (q : Fin k → n) {θ φ : ℝ}
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ)
    (hInvQ : IsUnit (Whatᵀ * Matrix.deimSelectionMatrix q)) :
    ‖A * ((1 : Matrix n n ℝ) - rightDeimProj What (Matrix.deimSelectionMatrix q))‖ ≤
      ‖What‖ * rightAmpFactor What q * (θ * (Matrix.toEuclideanLin A).singularValues k + φ) := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  exact l2_opNorm_sub_mul_rightDeimProj_le hk A Vhat Shat What q hSVD hInvQ

/-- **Column-space orthogonal residual bound for $C = A Q$**:
$\|(I - C C^\dagger) A\|_2 \le \|\widehat{W}_k\|_2 \, \tilde{\eta}_q \,
(\theta \sigma_{k+1}(A) + \varphi)$. -/
theorem l2_opNorm_one_sub_curColMatrix_pinv_mul_le
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix m n ℝ)
    (Vhat : Matrix m (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ) (What : Matrix n (Fin k) ℝ)
    (q : Fin k → n) {θ φ : ℝ}
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ)
    (hInvQ : IsUnit (Whatᵀ * Matrix.deimSelectionMatrix q)) :
    ‖((1 : Matrix m m ℝ) - curColMatrix A q * (curColMatrix A q).pinv) * A‖ ≤
      ‖What‖ * rightAmpFactor What q * (θ * (Matrix.toEuclideanLin A).singularValues k + φ) := by
  let C := curColMatrix A q
  let Q_proj := rightDeimProj What (Matrix.deimSelectionMatrix q)
  have hvanish : ((1 : Matrix m m ℝ) - C * C.pinv) * (A * Q_proj) = 0 := by
    calc ((1 : Matrix m m ℝ) - C * C.pinv) * (A * Q_proj)
        = ((1 : Matrix m m ℝ) * C - C * C.pinv * C) *
            ((Whatᵀ * Matrix.deimSelectionMatrix q)⁻¹ * Whatᵀ) := by
          simp only [C, Q_proj, curColMatrix_def, rightDeimProj_def, Matrix.sub_mul,
            Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  have heq : ((1 : Matrix m m ℝ) - C * C.pinv) * A =
      ((1 : Matrix m m ℝ) - C * C.pinv) * (A - A * Q_proj) := by
    rw [Matrix.mul_sub, hvanish, sub_zero]
  rw [heq]
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_one_sub_mul_pinv_le_one C))).trans
    (l2_opNorm_sub_mul_rightDeimProj_le hk A Vhat Shat What q hSVD hInvQ)

/-- **Row-space orthogonal residual bound for $R = P^{\mathsf{T}} A$**:
$\|A (I - R^\dagger R)\|_2 \le \|\widehat{V}_k\|_2 \, \tilde{\eta}_p \,
(\theta \sigma_{k+1}(A) + \varphi)$. -/
theorem l2_opNorm_mul_one_sub_pinv_curRowMatrix_le
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix m n ℝ)
    (Vhat : Matrix m (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ) (What : Matrix n (Fin k) ℝ)
    (p : Fin k → m) {θ φ : ℝ}
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ)
    (hInvP : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * Vhat)) :
    ‖A * ((1 : Matrix n n ℝ) - (curRowMatrix A p).pinv * curRowMatrix A p)‖ ≤
      ‖Vhat‖ * leftAmpFactor Vhat p * (θ * (Matrix.toEuclideanLin A).singularValues k + φ) := by
  let R := curRowMatrix A p
  let P_proj := Matrix.deimProj Vhat (Matrix.deimSelectionMatrix p)
  have hvanish : (P_proj * A) * ((1 : Matrix n n ℝ) - R.pinv * R) = 0 := by
    calc (P_proj * A) * ((1 : Matrix n n ℝ) - R.pinv * R)
        = (Vhat * ((Matrix.deimSelectionMatrix p)ᵀ * Vhat)⁻¹) *
            (R * (1 : Matrix n n ℝ) - R * R.pinv * R) := by
          simp only [R, P_proj, curRowMatrix_def, Matrix.deimProj_def, Matrix.mul_sub,
            Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.mul_one, Matrix.mul_pinv_mul_self, sub_self, Matrix.mul_zero]
  have heq : A * ((1 : Matrix n n ℝ) - R.pinv * R) =
      (A - P_proj * A) * ((1 : Matrix n n ℝ) - R.pinv * R) := by
    rw [Matrix.sub_mul, hvanish, sub_zero]
  rw [heq]
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (l2_opNorm_one_sub_pinv_mul_le_one R))).trans
    (l2_opNorm_sub_deimProj_mul_le hk A Vhat Shat What p hSVD hInvP)

/-- Combined column and row orthogonal projection residual bounds for $C = A Q$ and
$R = P^{\mathsf{T}} A$. -/
theorem cur_projection_residual_bounds
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix m n ℝ)
    (Vhat : Matrix m (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ) (What : Matrix n (Fin k) ℝ)
    (p : Fin k → m) (q : Fin k → n) {θ φ : ℝ}
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ)
    (hInvP : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * Vhat))
    (hInvQ : IsUnit (Whatᵀ * Matrix.deimSelectionMatrix q)) :
    ‖((1 : Matrix m m ℝ) - curColMatrix A q * (curColMatrix A q).pinv) * A‖ ≤
        ‖What‖ * rightAmpFactor What q * (θ * (Matrix.toEuclideanLin A).singularValues k + φ) ∧
      ‖A * ((1 : Matrix n n ℝ) - (curRowMatrix A p).pinv * curRowMatrix A p)‖ ≤
        ‖Vhat‖ * leftAmpFactor Vhat p * (θ * (Matrix.toEuclideanLin A).singularValues k + φ) :=
  ⟨l2_opNorm_one_sub_curColMatrix_pinv_mul_le hk A Vhat Shat What q hSVD hInvQ,
    l2_opNorm_mul_one_sub_pinv_curRowMatrix_le hk A Vhat Shat What p hSVD hInvP⟩

/-- **Inexact-SVD CUR approximation error bound (general index selection)**:
$\|A - C U R\|_2 \le (\|\widehat{W}_k\|_2 \, \tilde{\eta}_q + \|\widehat{V}_k\|_2 \, \tilde{\eta}_p)
(\theta \sigma_{k+1}(A) + \varphi)$. -/
theorem l2_opNorm_sub_curApprox_le
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix m n ℝ)
    (Vhat : Matrix m (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ) (What : Matrix n (Fin k) ℝ)
    (p : Fin k → m) (q : Fin k → n) {θ φ : ℝ}
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ)
    (hInvP : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * Vhat))
    (hInvQ : IsUnit (Whatᵀ * Matrix.deimSelectionMatrix q)) :
    ‖A - curApprox A p q‖ ≤
      (‖What‖ * rightAmpFactor What q + ‖Vhat‖ * leftAmpFactor Vhat p) *
        (θ * (Matrix.toEuclideanLin A).singularValues k + φ) := by
  let C := curColMatrix A q
  let R := curRowMatrix A p
  have hdecomp : A - curApprox A p q =
      ((1 : Matrix m m ℝ) - C * C.pinv) * A +
        (C * C.pinv) * (A * ((1 : Matrix n n ℝ) - R.pinv * R)) := by
    rw [curApprox_eq_mul_pinv]
    simp only [C, R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  rw [hdecomp, add_mul]
  exact (norm_add_le _ _).trans <|
    (add_le_add le_rfl ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_mul_pinv_le_one C)))).trans
      (add_le_add (l2_opNorm_one_sub_curColMatrix_pinv_mul_le hk A Vhat Shat What q hSVD hInvQ)
        (l2_opNorm_mul_one_sub_pinv_curRowMatrix_le hk A Vhat Shat What p hSVD hInvP))

/-- **Main inexact-SVD DEIM-CUR approximation theorem**: for $A \in \mathbb{R}^{m \times n}$ with
$1 \le k < \min(m, n)$ and greedy DEIM index vectors `p = Matrix.deimIndices Vhat` and
`q = Matrix.deimIndices What` computed from linearly independent inexact SVD factors satisfying
$\|A - \widehat{V}_k \widehat{S}_k \widehat{W}_k^{\mathsf{T}}\|_2 \le \theta \sigma_{k+1}(A) +
\varphi$, one has
$\|A - C U R\|_2 \le (\|\widehat{W}_k\|_2 \, \tilde{\eta}_q + \|\widehat{V}_k\|_2 \, \tilde{\eta}_p)
(\theta \sigma_{k+1}(A) + \varphi)$. -/
theorem l2_opNorm_sub_curApprox_deimIndices_le
    {m n k : ℕ} (hk : 1 ≤ k) (hmn : k < min m n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (Vhat : Matrix (Fin m) (Fin k) ℝ) (Shat : Matrix (Fin k) (Fin k) ℝ)
    (What : Matrix (Fin n) (Fin k) ℝ) {θ φ : ℝ}
    (hV : LinearIndependent ℝ Vhat.col) (hW : LinearIndependent ℝ What.col)
    (hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ θ * (Matrix.toEuclideanLin A).singularValues k + φ) :
    have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ‖A - curApprox A (Matrix.deimIndices Vhat) (Matrix.deimIndices What)‖ ≤
      (‖What‖ * rightAmpFactor What (Matrix.deimIndices What) +
          ‖Vhat‖ * leftAmpFactor Vhat (Matrix.deimIndices Vhat)) *
        (θ * (Matrix.toEuclideanLin A).singularValues k + φ) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact l2_opNorm_sub_curApprox_le hk A Vhat Shat What _ _ hSVD
    (Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_linearIndependent hV)
    (isUnit_transpose_mul_comm
      (Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_linearIndependent hW))

/-- Every matrix with orthonormal columns (`Matrix.IsUnitaryCols`) on a nonempty column index type
has unit Euclidean spectral norm $\|V\|_2 = 1$. -/
theorem l2_opNorm_eq_one_of_isUnitaryCols
    {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r] [Nonempty r]
    {V : Matrix m r ℝ} (hV : V.IsUnitaryCols) : ‖V‖ = 1 := by
  classical
  have hiso : ∀ x : EuclideanSpace ℝ r, ‖V.toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    calc ‖V.toEuclideanLin x‖ ^ 2
        = ⟪V.toEuclideanLin x, (1 : Matrix m m ℝ).toEuclideanLin (V.toEuclideanLin x)⟫_ℝ := by
          rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
            real_inner_self_eq_norm_sq]
      _ = ⟪x, (Vᴴ * (1 : Matrix m m ℝ) * V).toEuclideanLin x⟫_ℝ :=
          Matrix.inner_toEuclideanLin_toEuclideanLin V (1 : Matrix m m ℝ) x
      _ = ‖x‖ ^ 2 := by
          rw [Matrix.mul_one, Matrix.isUnitaryCols_iff.mp hV, Matrix.toEuclideanLin,
            Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  refine le_antisymm
    (Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ by
      rw [one_mul, hiso x]) ?_
  obtain ⟨j⟩ := ‹Nonempty r›
  let e : EuclideanSpace ℝ r := EuclideanSpace.single j (1 : ℝ)
  have he1 : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hle := Matrix.norm_toEuclideanLin_le V e
  rwa [hiso e, he1, mul_one] at hle

/-- **Exact-SVD Sorensen–Embree recovery**: when $V_k$ and $W_k$ have orthonormal columns and
$V_k S_k W_k^{\mathsf{T}} = A_k$ (`A.truncatedSVD k`), we have $\|V_k\|_2 = \|W_k\|_2 = 1$,
$\|A - V_k S_k W_k^{\mathsf{T}}\|_2 = \sigma_{k+1}(A)$, and
$\|A - C U R\|_2 \le (\eta_q + \eta_p) \sigma_{k+1}(A)$. -/
theorem l2_opNorm_sub_curApprox_exact_svd_le
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix m n ℝ)
    (Vk : Matrix m (Fin k) ℝ) (Sk : Matrix (Fin k) (Fin k) ℝ) (Wk : Matrix n (Fin k) ℝ)
    (p : Fin k → m) (q : Fin k → n)
    (hVk : Vk.IsUnitaryCols) (hWk : Wk.IsUnitaryCols)
    (hAk : Vk * Sk * Wkᵀ = A.truncatedSVD k)
    (hInvP : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * Vk))
    (hInvQ : IsUnit (Wkᵀ * Matrix.deimSelectionMatrix q)) :
    ‖Vk‖ = 1 ∧ ‖Wk‖ = 1 ∧
      ‖A - Vk * Sk * Wkᵀ‖ = (Matrix.toEuclideanLin A).singularValues k ∧
      ‖A - curApprox A p q‖ ≤
        (rightAmpFactor Wk q + leftAmpFactor Vk p) *
          (Matrix.toEuclideanLin A).singularValues k := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hV1 : ‖Vk‖ = 1 := l2_opNorm_eq_one_of_isUnitaryCols hVk
  have hW1 : ‖Wk‖ = 1 := l2_opNorm_eq_one_of_isUnitaryCols hWk
  have hrem : ‖A - Vk * Sk * Wkᵀ‖ = (Matrix.toEuclideanLin A).singularValues k := by
    rw [hAk, Matrix.l2_opNorm_sub_truncatedSVD]
  have hSVD : ‖A - Vk * Sk * Wkᵀ‖ ≤ 1 * (Matrix.toEuclideanLin A).singularValues k + 0 := by
    rw [hrem, one_mul, add_zero]
  have hcur := l2_opNorm_sub_curApprox_le hk A Vk Sk Wk p q hSVD hInvP hInvQ
  rw [hV1, hW1, one_mul, one_mul, one_mul, add_zero] at hcur
  exact ⟨hV1, hW1, hrem, hcur⟩

end InexactSVDBounds

/-! ### 4. Unit Lower-Triangular Inverse, Pseudoinverse, Weyl, and Exact-DEIM Bounds -/

section AmplificationBounds

private lemma one_add_sum_pow_two (m : ℕ) :
    1 + (∑ t ∈ Finset.range m, (2 : ℝ) ^ t) = (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]; ring

private lemma one_add_sum_pow_four (r : ℕ) :
    1 + (∑ t ∈ Finset.range r, (4 : ℝ) ^ t) = ((4 : ℝ) ^ r + 2) / 3 := by
  induction r with
  | zero => norm_num
  | succ r ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]; ring

private lemma sum_four_pow_add_two_div_three_le {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range k, ((4 : ℝ) ^ r + 2) / 3) ≤ (4 : ℝ) ^ k / 3 := by
  refine Nat.le_induction (by norm_num) (fun m hm ih ↦ ?_) k hk
  rw [Finset.sum_range_succ, pow_succ]
  have h4m : (4 : ℝ) ≤ (4 : ℝ) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hm
  linarith

/-- **Spectral-norm bound for the inverse of an entrywise-bounded unit lower-triangular matrix**:
if $L_1 \in \mathbb{R}^{k \times k}$ ($1 \le k$) has unit diagonal, vanishes strictly above the
diagonal, and satisfies $|(L_1)_{i j}| \le 1$, then $L_1$ is invertible and
$\|L_1^{-1}\|_2 \le 2^k / \sqrt{3}$. -/
theorem l2_opNorm_inv_unitLowerTriangular_le
    {k : ℕ} (hk : 1 ≤ k) (L₁ : Matrix (Fin k) (Fin k) ℝ)
    (hdiag : ∀ i : Fin k, L₁ i i = 1)
    (hupper : ∀ i j : Fin k, i < j → L₁ i j = 0)
    (hbound : ∀ i j : Fin k, |L₁ i j| ≤ 1) :
    IsUnit L₁ ∧ ‖L₁⁻¹‖ ≤ (2 : ℝ) ^ k / Real.sqrt 3 := by
  have htri : L₁.IsLowerTriangular := fun i j hij ↦ hupper i j hij
  have hdet1 : L₁.det = 1 := by rw [Matrix.det_of_isLowerTriangular L₁ htri]; simp [hdiag]
  have hdet : IsUnit L₁.det := hdet1 ▸ isUnit_one
  refine ⟨(Matrix.isUnit_iff_isUnit_det L₁).mpr hdet, ?_⟩
  let M : Matrix (Fin k) (Fin k) ℝ := L₁⁻¹
  have hLM : L₁ * M = 1 := Matrix.mul_nonsing_inv L₁ hdet
  have hM_upper : ∀ j : Fin k, ∀ n : ℕ, ∀ i : Fin k, (i : ℕ) = n → i < j → M i j = 0 := by
    intro j n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hin hij
      have hsum := congrFun (congrFun hLM i) j
      rw [Matrix.one_apply_ne (ne_of_lt hij), Matrix.mul_apply] at hsum
      have hsingle : (∑ s : Fin k, L₁ i s * M s j) = M i j := by
        rw [Finset.sum_eq_single i]
        · rw [hdiag i, one_mul]
        · intro s _ hsi
          rcases lt_trichotomy s i with hlt | rfl | hgt
          · rw [ih (s : ℕ) (hin ▸ hlt) s rfl (hlt.trans hij), mul_zero]
          · exact absurd rfl hsi
          · rw [hupper i s hgt, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact hsingle ▸ hsum
  have hM_diag : ∀ j : Fin k, M j j = 1 := fun j ↦ by
    have hsum := congrFun (congrFun hLM j) j
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at hsum
    have hsingle : (∑ s : Fin k, L₁ j s * M s j) = M j j := by
      rw [Finset.sum_eq_single j]
      · rw [hdiag j, one_mul]
      · intro s _ hsj
        rcases lt_trichotomy s j with hlt | rfl | hgt
        · rw [hM_upper j (s : ℕ) s rfl hlt, mul_zero]
        · exact absurd rfl hsj
        · rw [hupper j s hgt, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact hsingle ▸ hsum
  have hM_lower : ∀ j : Fin k, ∀ n : ℕ, ∀ i : Fin k,
      (i : ℕ) = n → j < i → |M i j| ≤ (2 : ℝ) ^ ((i : ℕ) - (j : ℕ) - 1) := by
    intro j n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hin hji
      have hsum := congrFun (congrFun hLM i) j
      rw [Matrix.one_apply_ne (ne_of_gt hji), Matrix.mul_apply] at hsum
      let S : Finset (Fin k) :=
        Finset.univ.filter fun s : Fin k ↦ (j : ℕ) ≤ (s : ℕ) ∧ (s : ℕ) < (i : ℕ)
      have hsplit : (∑ s : Fin k, L₁ i s * M s j) = M i j + ∑ s ∈ S, L₁ i s * M s j := by
        have hnotmem : i ∉ S := by simp [S]
        have hsub : (∑ s : Fin k, L₁ i s * M s j) = ∑ s ∈ insert i S, L₁ i s * M s j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_).symm
          simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          push Not at hs
          rcases hs with ⟨hsi, hcond⟩
          by_cases hjs : (j : ℕ) ≤ (s : ℕ)
          · have his_lt : i < s := lt_of_le_of_ne (hcond hjs) fun hval ↦ hsi hval.symm
            rw [hupper i s his_lt, zero_mul]
          · rw [hM_upper j (s : ℕ) s rfl (Nat.lt_of_not_ge hjs), mul_zero]
        rw [hsub, Finset.sum_insert hnotmem, hdiag i, one_mul]
      have hM_eq : M i j = -(∑ s ∈ S, L₁ i s * M s j) := eq_neg_of_add_eq_zero_left (hsplit ▸ hsum)
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl, hji⟩
      let S' : Finset (Fin k) := S.erase j
      have habs : |M i j| ≤ 1 + ∑ s ∈ S', (2 : ℝ) ^ ((s : ℕ) - (j : ℕ) - 1) := by
        rw [hM_eq, abs_neg]
        calc |∑ s ∈ S, L₁ i s * M s j|
            ≤ ∑ s ∈ S, |L₁ i s * M s j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ S, |M s j| := Finset.sum_le_sum fun s _ ↦ by
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hbound i s)
          _ = |M j j| + ∑ s ∈ S', |M s j| := (Finset.add_sum_erase S _ hjS).symm
          _ ≤ 1 + ∑ s ∈ S', (2 : ℝ) ^ ((s : ℕ) - (j : ℕ) - 1) := by
              rw [hM_diag j, abs_one]
              refine add_le_add le_rfl (Finset.sum_le_sum fun s hs ↦ ?_)
              simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                true_and] at hs
              exact ih (s : ℕ) (hin ▸ hs.2.2) s rfl
                (lt_of_le_of_ne hs.2.1 fun hval ↦ hs.1 hval.symm)
      have hbij : (∑ s ∈ S', (2 : ℝ) ^ ((s : ℕ) - (j : ℕ) - 1)) =
          ∑ t ∈ Finset.range ((i : ℕ) - (j : ℕ) - 1), (2 : ℝ) ^ t := by
        refine Finset.sum_bij (fun s _ ↦ (s : ℕ) - (j : ℕ) - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro s hs
          simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hs ⊢
          have hne : (s : ℕ) ≠ (j : ℕ) := fun hv ↦ hs.1 (Fin.ext hv)
          omega
        · intro s₁ hs₁ s₂ hs₂ heq
          simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            at hs₁ hs₂
          have hne₁ : (s₁ : ℕ) ≠ (j : ℕ) := fun hv ↦ hs₁.1 (Fin.ext hv)
          have hne₂ : (s₂ : ℕ) ≠ (j : ℕ) := fun hv ↦ hs₂.1 (Fin.ext hv)
          exact Fin.ext (by omega)
        · intro t ht
          rw [Finset.mem_range] at ht
          have hlt_k : (j : ℕ) + 1 + t < k := by have := i.isLt; omega
          refine ⟨⟨(j : ℕ) + 1 + t, hlt_k⟩, ?_, by simp; omega⟩
          simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff]
          omega
      rwa [hbij, one_add_sum_pow_two] at habs
  have hfrob : (∑ i : Fin k, ∑ j : Fin k, ‖M i j‖ ^ 2) ≤ (4 : ℝ) ^ k / 3 := by
    have hrow : ∀ i : Fin k, (∑ j : Fin k, ‖M i j‖ ^ 2) ≤ ((4 : ℝ) ^ (i : ℕ) + 2) / 3 := fun i ↦ by
      let T : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < (i : ℕ)
      have hi_not : i ∉ T := by simp [T]
      have hsub : (∑ j : Fin k, ‖M i j‖ ^ 2) = ‖M i i‖ ^ 2 + ∑ j ∈ T, ‖M i j‖ ^ 2 := by
        rw [← Finset.sum_insert (f := fun j : Fin k ↦ ‖M i j‖ ^ 2) hi_not]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        simp only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        push Not at hj
        rw [hM_upper j (i : ℕ) i rfl (lt_of_le_of_ne hj.2 fun hv ↦ hj.1 hv.symm), norm_zero,
          zero_pow two_ne_zero]
      rw [hsub, hM_diag i, norm_one, one_pow]
      have hT_le : (∑ j ∈ T, ‖M i j‖ ^ 2) ≤ ∑ t ∈ Finset.range (i : ℕ), (4 : ℝ) ^ t := by
        calc ∑ j ∈ T, ‖M i j‖ ^ 2
            ≤ ∑ j ∈ T, (4 : ℝ) ^ ((i : ℕ) - 1 - (j : ℕ)) := Finset.sum_le_sum fun j hj ↦ by
              rw [Finset.mem_filter] at hj
              have hle := hM_lower j (i : ℕ) i rfl hj.2
              have hexp : (i : ℕ) - (j : ℕ) - 1 = (i : ℕ) - 1 - (j : ℕ) := by omega
              rw [hexp] at hle; rw [Real.norm_eq_abs]
              calc |M i j| ^ 2
                  ≤ ((2 : ℝ) ^ ((i : ℕ) - 1 - (j : ℕ))) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) hle 2
                _ = (4 : ℝ) ^ ((i : ℕ) - 1 - (j : ℕ)) := by
                    rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ = ∑ t ∈ Finset.range (i : ℕ), (4 : ℝ) ^ t := by
              refine Finset.sum_bij (fun j _ ↦ (i : ℕ) - 1 - (j : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro j hj; simp only [T, Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
              · intro j₁ hj₁ j₂ hj₂ heq
                simp only [T, Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by omega)
              · intro t ht
                rw [Finset.mem_range] at ht
                have hlt_k : (i : ℕ) - 1 - t < k := by have := i.isLt; omega
                refine ⟨⟨(i : ℕ) - 1 - t, hlt_k⟩, ?_, by simp; omega⟩
                simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      linarith [one_add_sum_pow_four (i : ℕ)]
    calc ∑ i : Fin k, ∑ j : Fin k, ‖M i j‖ ^ 2
        ≤ ∑ i : Fin k, ((4 : ℝ) ^ (i : ℕ) + 2) / 3 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ∑ r ∈ Finset.range k, ((4 : ℝ) ^ r + 2) / 3 :=
          Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ((4 : ℝ) ^ r + 2) / 3) k
      _ ≤ (4 : ℝ) ^ k / 3 := sum_four_pow_add_two_div_three_le hk
  have hl2 : ‖M‖ ≤ Real.sqrt ((4 : ℝ) ^ k / 3) :=
    (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul M).1.trans (Real.sqrt_le_sqrt hfrob)
  have hsqrt : Real.sqrt ((4 : ℝ) ^ k / 3) = (2 : ℝ) ^ k / Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ k / Real.sqrt 3)]
    congr 1
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← pow_mul, mul_comm, pow_mul]
    norm_num
  rwa [hsqrt] at hl2

/-- **Left-inverse and Euclidean spectral-norm identity for `Matrix.pinv` at full column rank**:
when `0 < V.minSingularValue`, one has `V.pinv * V = 1` and
`‖V.pinv‖ = (V.minSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_eq_inv_minSingularValue
    {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {V : Matrix m r ℝ} (hpos : 0 < V.minSingularValue) :
    V.pinv * V = 1 ∧ ‖V.pinv‖ = (V.minSingularValue)⁻¹ := by
  obtain ⟨hr_ne, hinj_euc⟩ := (Matrix.minSingularValue_pos_iff V).mp hpos
  have hinj_mv : Function.Injective V.mulVec := fun x y hxy ↦
    WithLp.toLp_injective 2 (hinj_euc (WithLp.ofLp_injective 2 hxy))
  have hgram : IsUnit (Vᴴ * V).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective V).mpr hinj_mv)
  have hleft : V.pinv * V = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinj_mv, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hgram]
  refine ⟨hleft, le_antisymm ?_ ?_⟩
  · refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (inv_nonneg.mpr hpos.le) fun y ↦ ?_
    have hcomp : V.toEuclideanLin (V.pinv.toEuclideanLin y) = (V * V.pinv).toEuclideanLin y :=
      WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
    have hVy : ‖V.toEuclideanLin (V.pinv.toEuclideanLin y)‖ ≤ ‖y‖ := by
      rw [hcomp]
      exact (Matrix.norm_toEuclideanLin_le (V * V.pinv) y).trans
        (mul_le_of_le_one_left (norm_nonneg y) (l2_opNorm_mul_pinv_le_one V))
    exact (le_inv_mul_iff₀ hpos).mpr
      ((Matrix.minSingularValue_mul_norm_le V (V.pinv.toEuclideanLin y)).trans hVy)
  · let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ r)) :=
      ⟨Fintype.card r - 1, by
        rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
    let u : EuclideanSpace ℝ r := V.toEuclideanLin.rightSingularBasis idx
    have hu1 : ‖u‖ = 1 := V.toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hVu : ‖V.toEuclideanLin u‖ = V.minSingularValue := by
      simpa only [idx, Matrix.minSingularValue_def] using
        V.toEuclideanLin.norm_apply_rightSingularBasis idx
    have hpinv_Vu : V.pinv.toEuclideanLin (V.toEuclideanLin u) = u := by
      apply WithLp.ofLp_injective 2
      change V.pinv *ᵥ (V *ᵥ u.ofLp) = u.ofLp
      rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
    have hbound := Matrix.norm_toEuclideanLin_le V.pinv (V.toEuclideanLin u)
    rw [hpinv_Vu, hu1, hVu, mul_comm] at hbound
    exact (inv_le_iff_one_le_mul₀' hpos).mpr hbound

/-- **Weyl singular-value perturbation lower bound for `Matrix.minSingularValue`**:
$\sigma_{\min}(V) - \|\Delta\|_2 \le \sigma_{\min}(V + \Delta)$. -/
theorem minSingularValue_sub_l2_opNorm_le_add
    {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (V Δ : Matrix m r ℝ) : V.minSingularValue - ‖Δ‖ ≤ (V + Δ).minSingularValue := by
  by_cases hr : Nonempty r
  · let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ r)) :=
      ⟨Fintype.card r - 1, by
        rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
    let u : EuclideanSpace ℝ r := (V + Δ).toEuclideanLin.rightSingularBasis idx
    have hu1 : ‖u‖ = 1 := (V + Δ).toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hVDu : ‖(V + Δ).toEuclideanLin u‖ = (V + Δ).minSingularValue := by
      simpa only [idx, Matrix.minSingularValue_def] using
        (V + Δ).toEuclideanLin.norm_apply_rightSingularBasis idx
    have hVu : V.minSingularValue ≤ ‖V.toEuclideanLin u‖ := by
      simpa only [hu1, mul_one] using Matrix.minSingularValue_mul_norm_le V u
    have hsplit : V.toEuclideanLin u = (V + Δ).toEuclideanLin u - Δ.toEuclideanLin u := by
      rw [map_add, LinearMap.add_apply, add_sub_cancel_right]
    have htri : ‖V.toEuclideanLin u‖ ≤ (V + Δ).minSingularValue + ‖Δ‖ := by
      rw [hsplit]
      calc ‖(V + Δ).toEuclideanLin u - Δ.toEuclideanLin u‖
          ≤ ‖(V + Δ).toEuclideanLin u‖ + ‖Δ.toEuclideanLin u‖ := norm_sub_le _ _
        _ ≤ (V + Δ).minSingularValue + ‖Δ‖ * ‖u‖ := by
            rw [hVDu]; exact add_le_add le_rfl (Matrix.norm_toEuclideanLin_le Δ u)
        _ = (V + Δ).minSingularValue + ‖Δ‖ := by rw [hu1, mul_one]
    linarith
  · have _ : IsEmpty r := not_nonempty_iff.mp hr
    rw [Matrix.minSingularValue_of_isEmpty, Matrix.minSingularValue_of_isEmpty]
    linarith [norm_nonneg Δ]

/-- Subtractive form $\sigma_{\min}(V) - \|\Delta\|_2 \le \sigma_{\min}(V - \Delta)$ of the Weyl
perturbation lower bound. -/
theorem minSingularValue_sub_l2_opNorm_le_sub
    {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (V Δ : Matrix m r ℝ) : V.minSingularValue - ‖Δ‖ ≤ (V - Δ).minSingularValue := by
  simpa only [sub_eq_add_neg, norm_neg] using minSingularValue_sub_l2_opNorm_le_add V (-Δ)

private lemma deimIndicesPrefix_castLE {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {k : ℕ} (U : Matrix n (Fin k) ℝ) :
    ∀ {j s : ℕ} (hjs : j ≤ s) (hs : s ≤ k) (a : Fin j),
      Matrix.deimIndicesPrefix U s hs (Fin.castLE hjs a) =
        Matrix.deimIndicesPrefix U j (hjs.trans hs) a := by
  intro j s
  induction s with
  | zero => intro hjs _ a; have hj0 := Nat.eq_zero_of_le_zero hjs; subst hj0; exact a.elim0
  | succ s ih =>
    intro hjs hs a
    rcases Nat.of_le_succ hjs with hj_le_s | rfl
    · have hcast : Fin.castLE hjs a = (Fin.castLE hj_le_s a).castSucc := Fin.ext rfl
      rw [hcast, Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def, Fin.snoc_castSucc]
      exact ih hj_le_s (Nat.le_of_succ_le hs) a
    · rfl

private lemma deimIndices_apply_eq_deimArgmax {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {k : ℕ} (U : Matrix n (Fin k) ℝ) (j : Fin k) :
    Matrix.deimIndices U j =
      Matrix.deimArgmax
        (Matrix.deimResidual (Matrix.deimPrefixMatrix U j (Nat.le_of_lt j.isLt))
          (Matrix.deimIndicesPrefix U j (Nat.le_of_lt j.isLt)) (fun i ↦ U i j)) := by
  have hj1 : (j : ℕ) + 1 ≤ k := j.isLt
  have hj_eq : j = Fin.castLE hj1 (Fin.last (j : ℕ)) := Fin.ext rfl
  conv_lhs => rw [Matrix.deimIndices_def, hj_eq]
  rw [deimIndicesPrefix_castLE U hj1 le_rfl (Fin.last (j : ℕ)),
    Matrix.deimIndicesPrefix_succ U (j : ℕ) hj1, Matrix.deimGreedyStep_def, Fin.snoc_last]

private lemma deimResidual_ne_zero_of_col_li {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {k : ℕ} {U : Matrix n (Fin k) ℝ} (hLI : LinearIndependent ℝ U.col) (j : Fin k) :
    Matrix.deimResidual (Matrix.deimPrefixMatrix U j (Nat.le_of_lt j.isLt))
      (Matrix.deimIndicesPrefix U j (Nat.le_of_lt j.isLt)) (fun i ↦ U i j) ≠ 0 := by
  intro h0
  let hj : (j : ℕ) ≤ k := Nat.le_of_lt j.isLt
  rw [Matrix.deimResidual_def] at h0
  obtain ⟨c, hUc⟩ : ∃ c : Fin j → ℝ,
      (fun i ↦ U i j) = Matrix.deimPrefixMatrix U j hj *ᵥ c := ⟨_, sub_eq_zero.mp h0⟩
  have hcol : U.col j = ∑ a : Fin j, c a • U.col (Fin.castLE hj a) := by
    ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hUc i
  have hmem : U.col j ∈ Submodule.span ℝ (U.col '' Set.range (Fin.castLE hj)) := by
    rw [hcol]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hj a, ⟨a, rfl⟩, rfl⟩)
  have hnotmem : j ∉ Set.range (Fin.castLE hj) := by
    rintro ⟨a, ha⟩; exact absurd (congrArg Fin.val ha) (Nat.ne_of_lt a.isLt)
  exact hLI.notMem_span_image hnotmem hmem

/-- **Exact-DEIM left amplification bound on an inexact SVD factor**: for any
$\widehat{V}_k \in \mathbb{R}^{m \times k}$ with $\sigma_{\min}(\widehat{V}_k) > 0$ and greedy DEIM
indices $p = \mathrm{DEIM}(\widehat{V}_k)$,
$\tilde{\eta}_p \le \sqrt{\frac{m k}{3}} \, \frac{2^k}{\sigma_{\min}(\widehat{V}_k)}$. -/
theorem leftAmpFactor_deimIndices_le
    {m k : ℕ} [NeZero m] (Vhat : Matrix (Fin m) (Fin k) ℝ)
    (hpos : 0 < Vhat.minSingularValue) :
    leftAmpFactor Vhat (Matrix.deimIndices Vhat) ≤
      Real.sqrt ((m : ℝ) * k / 3) * ((2 : ℝ) ^ k / Vhat.minSingularValue) := by
  obtain ⟨hk_ne, hinj_euc⟩ := (Matrix.minSingularValue_pos_iff Vhat).mp hpos
  have hk : 1 ≤ k := Fin.pos_iff_nonempty.mpr hk_ne
  have hLI : LinearIndependent ℝ Vhat.col := Matrix.mulVec_injective_iff.mp fun x y hxy ↦
    WithLp.toLp_injective 2 (hinj_euc (WithLp.ofLp_injective 2 hxy))
  obtain ⟨hpinv_left, hpinv_norm⟩ := l2_opNorm_pinv_eq_inv_minSingularValue hpos
  let p : Fin k → Fin m := Matrix.deimIndices Vhat
  let P : Matrix (Fin m) (Fin k) ℝ := Matrix.deimSelectionMatrix p
  let res : (j : Fin k) → (Fin m → ℝ) := fun j ↦
    Matrix.deimResidual (Matrix.deimPrefixMatrix Vhat j (Nat.le_of_lt j.isLt))
      (Matrix.deimIndicesPrefix Vhat j (Nat.le_of_lt j.isLt)) (fun i ↦ Vhat i j)
  let piv : Fin k → ℝ := fun j ↦ res j (Matrix.deimArgmax (res j))
  have hpiv_ne : ∀ j : Fin k, piv j ≠ 0 := fun j ↦
    Matrix.deimArgmax_apply_ne_zero (deimResidual_ne_zero_of_col_li hLI j)
  let L : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j ↦ res j i / piv j
  have hL_abs : ∀ i : Fin m, ∀ j : Fin k, |L i j| ≤ 1 := fun i j ↦ by
    change |res j i / piv j| ≤ 1; rw [abs_div]
    exact div_le_one_of_le₀ (Matrix.le_abs_deimArgmax (res j) i) (abs_nonneg _)
  have hL_norm : ‖L‖ ≤ Real.sqrt ((m : ℝ) * k) := by
    refine (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul L).1.trans
      (Real.sqrt_le_sqrt ?_)
    calc ∑ i : Fin m, ∑ j : Fin k, ‖L i j‖ ^ 2
        ≤ ∑ _i : Fin m, ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]
            simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hL_abs i j) 2
      _ = (m : ℝ) * k := by simp
  let L₁ : Matrix (Fin k) (Fin k) ℝ := Pᵀ * L
  have hL₁_diag : ∀ j : Fin k, L₁ j j = 1 := fun j ↦ by
    change (Pᵀ * L) j j = 1; rw [Matrix.transpose_deimSelectionMatrix_mul]
    change res j (p j) / piv j = 1
    rw [show p j = Matrix.deimArgmax (res j) from deimIndices_apply_eq_deimArgmax Vhat j]
    exact div_self (hpiv_ne j)
  have hL₁_upper : ∀ i j : Fin k, i < j → L₁ i j = 0 := fun i j hij ↦ by
    change (Pᵀ * L) i j = 0; rw [Matrix.transpose_deimSelectionMatrix_mul]
    change res j (p i) / piv j = 0
    let hj : (j : ℕ) ≤ k := Nat.le_of_lt j.isLt
    let a : Fin j := ⟨i, hij⟩
    have hpi : p i = Matrix.deimIndicesPrefix Vhat j hj a := by
      have hp_def : p i = Matrix.deimIndicesPrefix Vhat k le_rfl i :=
        congrFun (Matrix.deimIndices_def Vhat) i
      rw [hp_def, show i = Fin.castLE hj a from Fin.ext rfl,
        deimIndicesPrefix_castLE Vhat hj le_rfl a]
    have hInv_prev := (Matrix.deimIndicesPrefix_injective_and_isUnit hLI j hj).2
    let E_prev := Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix Vhat j hj)
    let U_prev := Matrix.deimPrefixMatrix Vhat j hj
    have hEt_res : E_prevᵀ *ᵥ res j = 0 := by
      change E_prevᵀ *ᵥ Matrix.deimResidual U_prev (Matrix.deimIndicesPrefix Vhat j hj) _ = 0
      rw [Matrix.deimResidual_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv (E_prevᵀ * U_prev) ((Matrix.isUnit_iff_isUnit_det _).mp hInv_prev),
        Matrix.one_mulVec, sub_self]
    have ha := congrFun hEt_res a
    rw [Matrix.transpose_deimSelectionMatrix_mulVec, Function.comp_apply, ← hpi,
      Pi.zero_apply] at ha
    rw [ha, zero_div]
  have hL₁_bound : ∀ i j : Fin k, |L₁ i j| ≤ 1 := fun i j ↦ by
    change |(Pᵀ * L) i j| ≤ 1; rw [Matrix.transpose_deimSelectionMatrix_mul]; exact hL_abs (p i) j
  obtain ⟨hL₁_unit, hL₁_inv_le⟩ :=
    l2_opNorm_inv_unitLowerTriangular_le hk L₁ hL₁_diag hL₁_upper hL₁_bound
  let E_pref : (j : Fin k) → Matrix (Fin k) (Fin j) ℝ := fun j ↦
    Matrix.of fun s a ↦ if s = Fin.castLE (Nat.le_of_lt j.isLt) a then 1 else 0
  have hVE : ∀ j : Fin k,
      Vhat * E_pref j = Matrix.deimPrefixMatrix Vhat j (Nat.le_of_lt j.isLt) := fun j ↦ by
    ext i a; simp [E_pref, Matrix.mul_apply, Matrix.deimPrefixMatrix_apply]
  let coeff : (j : Fin k) → (Fin j → ℝ) := fun j ↦
    let hj : (j : ℕ) ≤ k := Nat.le_of_lt j.isLt
    let U_prev := Matrix.deimPrefixMatrix Vhat j hj
    let E_prev := Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix Vhat j hj)
    (E_prevᵀ * U_prev)⁻¹ *ᵥ (E_prevᵀ *ᵥ fun i ↦ Vhat i j)
  let c_col : Fin k → Fin k → ℝ := fun j ↦
    (piv j)⁻¹ • (Pi.single j (1 : ℝ) - E_pref j *ᵥ coeff j)
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun s j ↦ c_col j s
  have hvec : ∀ j : Fin k, Vhat *ᵥ c_col j = (piv j)⁻¹ • res j := fun j ↦ by
    have hmul : Vhat *ᵥ (E_pref j *ᵥ coeff j) =
        Matrix.deimPrefixMatrix Vhat j (Nat.le_of_lt j.isLt) *ᵥ coeff j := by
      rw [Matrix.mulVec_mulVec, hVE j]
    dsimp only [c_col]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hmul]
    dsimp only [res]
    rw [Matrix.deimResidual_def]
    congr 2
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    rfl
  have hVC : Vhat * C = L := by
    ext i j
    have hmul_col : (Vhat * C) i j = (Vhat *ᵥ c_col j) i := by
      simp [C, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul_col, hvec j, Pi.smul_apply, smul_eq_mul]
    change (piv j)⁻¹ * res j i = res j i / piv j
    rw [div_eq_mul_inv, mul_comm]
  have hL₁_fac : (Pᵀ * Vhat) * C = L₁ := by
    change (Pᵀ * Vhat) * C = Pᵀ * L; rw [Matrix.mul_assoc, hVC]
  have hright_inv : (Pᵀ * Vhat) * (C * L₁⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, hL₁_fac,
      Matrix.mul_nonsing_inv L₁ ((Matrix.isUnit_iff_isUnit_det L₁).mp hL₁_unit)]
  have hinv_eq : (Pᵀ * Vhat)⁻¹ = (Vhat.pinv * L) * L₁⁻¹ := by
    have hC_eq : C = Vhat.pinv * L := by rw [← hVC, ← Matrix.mul_assoc, hpinv_left, Matrix.one_mul]
    rw [Matrix.inv_eq_right_inv hright_inv, hC_eq]
  change ‖(Pᵀ * Vhat)⁻¹‖ ≤ _
  rw [hinv_eq]
  calc ‖(Vhat.pinv * L) * L₁⁻¹‖
      ≤ (‖Vhat.pinv‖ * ‖L‖) * ‖L₁⁻¹‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ((Vhat.minSingularValue)⁻¹ * Real.sqrt ((m : ℝ) * k)) * ((2 : ℝ) ^ k / Real.sqrt 3) := by
        rw [hpinv_norm]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL_norm (inv_nonneg.mpr hpos.le))
          hL₁_inv_le (norm_nonneg _) (by positivity)
    _ = Real.sqrt ((m : ℝ) * k / 3) * ((2 : ℝ) ^ k / Vhat.minSingularValue) := by
        rw [Real.sqrt_div (by positivity : 0 ≤ (m : ℝ) * k) 3]
        simp only [div_eq_mul_inv]; ring

/-- **Exact-DEIM right amplification bound on an inexact SVD factor**: for any
$\widehat{W}_k \in \mathbb{R}^{n \times k}$ with $\sigma_{\min}(\widehat{W}_k) > 0$ and greedy DEIM
indices $q = \mathrm{DEIM}(\widehat{W}_k)$,
$\tilde{\eta}_q \le \sqrt{\frac{n k}{3}} \, \frac{2^k}{\sigma_{\min}(\widehat{W}_k)}$. -/
theorem rightAmpFactor_deimIndices_le
    {n k : ℕ} [NeZero n] (What : Matrix (Fin n) (Fin k) ℝ)
    (hpos : 0 < What.minSingularValue) :
    rightAmpFactor What (Matrix.deimIndices What) ≤
      Real.sqrt ((n : ℝ) * k / 3) * ((2 : ℝ) ^ k / What.minSingularValue) := by
  rw [rightAmpFactor_eq_leftAmpFactor]
  exact leftAmpFactor_deimIndices_le What hpos

/-- Combined exact-DEIM amplification bounds on inexact left and right SVD factors. -/
theorem ampFactors_deimIndices_le
    {m n k : ℕ} [NeZero m] [NeZero n]
    (Vhat : Matrix (Fin m) (Fin k) ℝ) (What : Matrix (Fin n) (Fin k) ℝ)
    (hV : 0 < Vhat.minSingularValue) (hW : 0 < What.minSingularValue) :
    leftAmpFactor Vhat (Matrix.deimIndices Vhat) ≤
        Real.sqrt ((m : ℝ) * k / 3) * ((2 : ℝ) ^ k / Vhat.minSingularValue) ∧
      rightAmpFactor What (Matrix.deimIndices What) ≤
        Real.sqrt ((n : ℝ) * k / 3) * ((2 : ℝ) ^ k / What.minSingularValue) :=
  ⟨leftAmpFactor_deimIndices_le Vhat hV, rightAmpFactor_deimIndices_le What hW⟩

end AmplificationBounds

/-! ### 5. Non-Degenerate Intended-Domain Witness (`3 × 3`, `k = 1`) -/

section NonVacuityWitness

private lemma fin_three_col_minSingularValue_pos_and_li
    {M : Matrix (Fin 3) (Fin 1) ℝ} (h0 : 1 ≤ M 0 0) :
    0 < M.minSingularValue ∧ LinearIndependent ℝ M.col := by
  have hpos : 0 < M.minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    change 0 < (Matrix.toEuclideanLin M).singularValues 0
    rw [← Matrix.l2_opNorm_eq_singularValues_zero]
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hval0 : (M.toEuclideanLin e0) 0 = M 0 0 := by simp [e0, Matrix.toLpLin_apply]
    have hle0 : M 0 0 ≤ ‖M.toEuclideanLin e0‖ := by
      have h := PiLp.norm_apply_le (M.toEuclideanLin e0) 0
      rw [hval0, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h
      exact h
    have hle1 := Matrix.norm_toEuclideanLin_le M e0
    rw [he0, mul_one] at hle1
    linarith
  have hinj := ((Matrix.minSingularValue_pos_iff M).mp hpos).2
  exact ⟨hpos, Matrix.mulVec_injective_iff.mp fun x y hxy ↦
    WithLp.toLp_injective 2 (hinj (WithLp.ofLp_injective 2 hxy))⟩

/-- **Joint intended-domain non-vacuity witness on `Matrix (Fin 3) (Fin 3) ℝ` (`k = 1`)**:
there exist a nonsingular $3 \times 3$ matrix $A$ with $\sigma_2(A) = 2 > 0$ and genuinely
non-orthonormal inexact rank-$1$ factors $\widehat{V}_1, \widehat{S}_1, \widehat{W}_1$
($\widehat{V}_1^{\mathsf{T}} \widehat{V}_1 \ne I_1$, $\widehat{W}_1^{\mathsf{T}} \widehat{W}_1 \ne
I_1$, $\sigma_{\min}(\widehat{V}_1) > 0$, $\sigma_{\min}(\widehat{W}_1) > 0$) jointly satisfying
the inexact-SVD hypothesis, invertible greedy DEIM submatrices, and all CUR residual and
amplification bounds. -/
theorem inexact_cur_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ)
      (Vhat : Matrix (Fin 3) (Fin 1) ℝ)
      (Shat : Matrix (Fin 1) (Fin 1) ℝ)
      (What : Matrix (Fin 3) (Fin 1) ℝ),
      1 < min 3 3 ∧
      IsUnit A ∧
      (Matrix.toEuclideanLin A).singularValues 1 = 2 ∧
      ¬ Vhat.IsUnitaryCols ∧
      ¬ What.IsUnitaryCols ∧
      0 < Vhat.minSingularValue ∧
      0 < What.minSingularValue ∧
      LinearIndependent ℝ Vhat.col ∧
      LinearIndependent ℝ What.col ∧
      ‖A - Vhat * Shat * Whatᵀ‖ ≤ 1 * (Matrix.toEuclideanLin A).singularValues 1 + 2 ∧
      IsUnit ((Matrix.deimSelectionMatrix (Matrix.deimIndices Vhat))ᵀ * Vhat) ∧
      IsUnit (Whatᵀ * Matrix.deimSelectionMatrix (Matrix.deimIndices What)) ∧
      ‖A - curApprox A (Matrix.deimIndices Vhat) (Matrix.deimIndices What)‖ ≤
        (‖What‖ * rightAmpFactor What (Matrix.deimIndices What) +
            ‖Vhat‖ * leftAmpFactor Vhat (Matrix.deimIndices Vhat)) *
          (1 * (Matrix.toEuclideanLin A).singularValues 1 + 2) ∧
      leftAmpFactor Vhat (Matrix.deimIndices Vhat) ≤
        Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3) * ((2 : ℝ) ^ (1 : ℕ) / Vhat.minSingularValue) ∧
      rightAmpFactor What (Matrix.deimIndices What) ≤
        Real.sqrt (((3 : ℕ) : ℝ) * (1 : ℕ) / 3) * ((2 : ℝ) ^ (1 : ℕ) / What.minSingularValue) := by
  let d : Fin 3 → ℝ := ![4, 2, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  let Vhat : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![2], ![1], ![0]]
  let Shat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ) / 2]]
  let What : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![3], ![0], ![1]]
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : A.det = 8 := by simp [A, d, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
    exact hdet ▸ isUnit_iff_ne_zero.mpr (by norm_num)
  have hσ1 : (Matrix.toEuclideanLin A).singularValues 1 = 2 := by
    have hd_nonneg : ∀ i : Fin 3, 0 ≤ d i := fun i ↦ by fin_cases i <;> norm_num [d]
    have hd_anti : Antitone d := fun i j hij ↦ by
      revert hij; fin_cases i <;> fin_cases j <;> norm_num [d]
    have hA_fac : A = ((1 : Matrix.unitaryGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        Matrix.diagonal (fun i : Fin 3 ↦ (d i : ℝ)) *
        ((1 : Matrix.unitaryGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by simp; rfl
    simpa [d] using Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      A d hd_nonneg hd_anti 1 1 hA_fac (1 : Fin 3)
  have hV_not_unitary : ¬ Vhat.IsUnitaryCols := fun h ↦ by
    have h00 := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp h) 0) 0
    simp [Vhat, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hW_not_unitary : ¬ What.IsUnitaryCols := fun h ↦ by
    have h00 := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp h) 0) 0
    simp [What, Matrix.mul_apply, Fin.sum_univ_three] at h00
  obtain ⟨hV_pos, hV_li⟩ :=
    fin_three_col_minSingularValue_pos_and_li (M := Vhat) (by norm_num [Vhat])
  obtain ⟨hW_pos, hW_li⟩ :=
    fin_three_col_minSingularValue_pos_and_li (M := What) (by norm_num [What])
  have hSVD : ‖A - Vhat * Shat * Whatᵀ‖ ≤ 1 * (Matrix.toEuclideanLin A).singularValues 1 + 2 := by
    rw [hσ1]
    have hfrob := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul
      (A - Vhat * Shat * Whatᵀ)).1
    have hsum :
        (∑ i : Fin 3, ∑ j : Fin 3, ‖(A - Vhat * Shat * Whatᵀ) i j‖ ^ 2) ≤ 16 := by
      simp only [Fin.sum_univ_three]
      simp [A, d, Vhat, Shat, What, Matrix.vecHead, Function.swap, Real.norm_eq_abs]
      norm_num
    have hsqrt16 : Real.sqrt 16 = (4 : ℝ) := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [hfrob.trans (Real.sqrt_le_sqrt hsum), hsqrt16]
  have hInvP := Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_linearIndependent hV_li
  have hInvQ := isUnit_transpose_mul_comm
    (Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_linearIndependent hW_li)
  exact ⟨A, Vhat, Shat, What, by decide, hA_unit, hσ1, hV_not_unitary, hW_not_unitary,
    hV_pos, hW_pos, hV_li, hW_li, hSVD, hInvP, hInvQ,
    l2_opNorm_sub_curApprox_deimIndices_le le_rfl (by decide) A Vhat Shat What hV_li hW_li hSVD,
    leftAmpFactor_deimIndices_le Vhat hV_pos, rightAmpFactor_deimIndices_le What hW_pos⟩

end NonVacuityWitness

end Papers.arxiv_2609_24509
