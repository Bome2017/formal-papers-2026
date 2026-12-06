module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Jaap Eising, Florian Dörfler,
   "Soft projections for robust data-driven control", arXiv:2604.00900 (v1),
   https://arxiv.org/abs/2604.00900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import TauCeti.Analysis.Matrix.Sqrt

import Papers.arxiv_2604_00900.Preliminaries
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Singular-Value and Spectral Norm Helpers

This module provides the singular-value definitions (`sigmaMax`, `sigmaMin`) and pure
spectral/matrix-norm helper lemmas supporting the Section III.A approximation error bounds of
András Sasfi, Jaap Eising, and Florian Dörfler, *Soft projections for robust data-driven control*
(`arXiv:2604.00900v1`).
-/

public section

namespace Papers.arxiv_2604_00900

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

section SpectralHelpers

variable {n d D : Type*} [Fintype n] [DecidableEq n]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]

/-- The largest singular value $\sigma_{\max}(M) = \sigma_0(M)$ of a matrix `M : Matrix r c ℝ`
(Section III.A, line 302). -/
@[expose, nolint defsWithUnderscore]
noncomputable def sigmaMax {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) : ℝ :=
  (toEuclideanLin M).singularValues 0

/-- The smallest row-dimension singular value $\sigma_{\min}(M) = \sigma_{|r|-1}(M)$ of a matrix
`M : Matrix r c ℝ` (Section III.A, line 302). -/
@[expose, nolint defsWithUnderscore]
noncomputable def sigmaMin {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) : ℝ :=
  (toEuclideanLin M).singularValues (Fintype.card r - 1)

/-- Definitional expansion of `sigmaMax`. -/
theorem sigmaMax_def {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) :
    sigmaMax M = (toEuclideanLin M).singularValues 0 := rfl

/-- Definitional expansion of `sigmaMin`. -/
theorem sigmaMin_def {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) :
    sigmaMin M = (toEuclideanLin M).singularValues (Fintype.card r - 1) := rfl

/-- The largest singular value `sigmaMax M` coincides with the Euclidean spectral norm `‖M‖`. -/
theorem sigmaMax_eq_norm {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) : sigmaMax M = ‖M‖ :=
  (l2_opNorm_eq_singularValues_zero M).symm

/-- Nonnegativity of `sigmaMin M`. -/
theorem sigmaMin_nonneg {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) : 0 ≤ sigmaMin M :=
  (toEuclideanLin M).singularValues_nonneg _

/-- Whenever `M : Matrix r c ℝ` is wide or square (`Fintype.card r ≤ Fintype.card c`, matching
the paper's standing assumption $D \ge qL \ge d$), `sigmaMin M` coincides with the standard
smallest singular value $\sigma_{\min(|r|, |c|)}(M)$. -/
theorem sigmaMin_eq_singularValues_min_card {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (hrc : Fintype.card r ≤ Fintype.card c) :
    sigmaMin M = (toEuclideanLin M).singularValues (min (Fintype.card r) (Fintype.card c) - 1) := by
  rw [sigmaMin_def, Nat.min_eq_left hrc]

omit [DecidableEq n] [Fintype D] [DecidableEq D] in
private lemma norm_le_one_of_transpose_mul_self_eq_one {B : Matrix n d ℝ} (hB : Bᵀ * B = 1) :
    ‖B‖ ≤ 1 := by
  have hsq : ‖B‖ * ‖B‖ = ‖(1 : Matrix d d ℝ)‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self B, conjTranspose_eq_transpose_of_trivial, hB]
  have hdiag1 : diagonal (fun _ : d ↦ (1 : ℝ)) = 1 := by
    ext i j; simp [diagonal, Matrix.one_apply]
  have h1 : ‖(1 : Matrix d d ℝ)‖ ≤ 1 := by
    rw [← hdiag1, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg B]

omit [Fintype D] [DecidableEq D] in
private lemma norm_transpose_le_one_of_transpose_mul_self_eq_one {B : Matrix n d ℝ}
    (hB : Bᵀ * B = 1) : ‖Bᵀ‖ ≤ 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  exact norm_le_one_of_transpose_mul_self_eq_one hB

omit [DecidableEq n] in
/-- Isometric left multiplication by an orthonormal-column matrix $B$ ($B^\top B = I$):
$\|B S\|_2 = \|S\|_2$ (used in Appendix line 591 to rewrite $2 \|B S\|_2 \|E\|_2$ as
$2 \|S\|_2 \|E\|_2$). -/
theorem norm_mul_eq_of_transpose_mul_self_eq_one {B : Matrix n d ℝ} (hB : Bᵀ * B = 1)
    (S : Matrix d D ℝ) : ‖B * S‖ = ‖S‖ := by
  classical
  have hB1 := norm_le_one_of_transpose_mul_self_eq_one hB
  have hBt1 := norm_transpose_le_one_of_transpose_mul_self_eq_one hB
  refine le_antisymm ?_ ?_
  · calc ‖B * S‖ ≤ ‖B‖ * ‖S‖ := l2_opNorm_mul B S
      _ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right hB1 (norm_nonneg S)
      _ = ‖S‖ := one_mul _
  · calc ‖S‖ = ‖Bᵀ * (B * S)‖ := by rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
      _ ≤ ‖Bᵀ‖ * ‖B * S‖ := l2_opNorm_mul Bᵀ (B * S)
      _ ≤ 1 * ‖B * S‖ := mul_le_mul_of_nonneg_right hBt1 (norm_nonneg _)
      _ = ‖B * S‖ := one_mul _

omit [Fintype D] [DecidableEq D] in
/-- Isometric two-sided multiplication by an orthonormal-column matrix $B$ ($B^\top B = I$):
$\|B X B^\top\|_2 = \|X\|_2$ (Appendix lines 578–579). -/
theorem norm_mul_mul_transpose_eq_of_transpose_mul_self_eq_one {B : Matrix n d ℝ}
    (hB : Bᵀ * B = 1) (X : Matrix d d ℝ) : ‖B * X * Bᵀ‖ = ‖X‖ := by
  have hB1 := norm_le_one_of_transpose_mul_self_eq_one hB
  have hBt1 := norm_transpose_le_one_of_transpose_mul_self_eq_one hB
  refine le_antisymm ?_ ?_
  · calc ‖B * X * Bᵀ‖ ≤ ‖B * X‖ * ‖Bᵀ‖ := l2_opNorm_mul (B * X) Bᵀ
      _ ≤ (‖B‖ * ‖X‖) * ‖Bᵀ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul B X) (norm_nonneg Bᵀ)
      _ ≤ (1 * ‖X‖) * 1 := by
          gcongr
      _ = ‖X‖ := by ring
  · have hX : X = Bᵀ * (B * X * Bᵀ) * B := by
      calc X = (Bᵀ * B) * X * (Bᵀ * B) := by rw [hB, Matrix.one_mul, Matrix.mul_one]
        _ = Bᵀ * (B * X * Bᵀ) * B := by simp only [Matrix.mul_assoc]
    calc ‖X‖ = ‖Bᵀ * (B * X * Bᵀ) * B‖ := congrArg norm hX
      _ ≤ ‖Bᵀ * (B * X * Bᵀ)‖ * ‖B‖ := l2_opNorm_mul _ B
      _ ≤ (‖Bᵀ‖ * ‖B * X * Bᵀ‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul Bᵀ _) (norm_nonneg B)
      _ ≤ (1 * ‖B * X * Bᵀ‖) * 1 := by
          gcongr
      _ = ‖B * X * Bᵀ‖ := by ring

private lemma sq_sigmaMin_eq_eigenvalues₀_last {r c : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] [Fintype c] [DecidableEq c] (M : Matrix r c ℝ) :
    sigmaMin M ^ 2 =
      (isHermitian_mul_conjTranspose_self M).eigenvalues₀
        ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hlt : Fintype.card r - 1 < Fintype.card r := Nat.sub_lt Fintype.card_pos Nat.one_pos
  have h1 := (toEuclideanLin M).sq_singularValues_eq_eigenvalues_self_comp_adjoint
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := r)) hlt
  rw [sigmaMin_def, h1]
  unfold Matrix.IsHermitian.eigenvalues₀
  have hcomp : toEuclideanLin M ∘ₗ LinearMap.adjoint (toEuclideanLin M) =
      toEuclideanLin (M * Mᴴ) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul_same]
  congr! 2

private lemma sq_sigmaMin_le_eigenvalues_mul_transpose {r c : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] [Fintype c] [DecidableEq c] (M : Matrix r c ℝ) (j : r) :
    sigmaMin M ^ 2 ≤ (isHermitian_mul_conjTranspose_self M).eigenvalues j := by
  rw [sq_sigmaMin_eq_eigenvalues₀_last M]
  unfold Matrix.IsHermitian.eigenvalues
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card r))
  apply (isHermitian_mul_conjTranspose_self M).eigenvalues₀_antitone
  exact Nat.le_sub_one_of_lt (e.symm j).isLt

/-- **Spectral inverse norm bound for regularized Gram operators**
(Appendix line 593 and line 582): for any `M : Matrix r c ℝ` (`[Nonempty r]`) and $\delta > 0$,
$$\left\|\left(\frac{1}{\delta} M M^\top + I\right)^{-1}\right\|_2 \le
  \frac{\delta}{\sigma_{\min}^2(M) + \delta} \le 1.$$ -/
theorem norm_inv_smul_mul_transpose_add_one_le {r c : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] [Fintype c] [DecidableEq c] (M : Matrix r c ℝ) {delta : ℝ}
    (hdelta : 0 < delta) :
    ‖((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ ≤ delta / (sigmaMin M ^ 2 + delta) ∧
      ‖((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ ≤ 1 := by
  have hG : (M * Mᴴ).IsHermitian := isHermitian_mul_conjTranspose_self M
  have hG_eq : M * Mᵀ = M * Mᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
  let U := hG.eigenvectorUnitary
  let μ : r → ℝ := hG.eigenvalues
  let d : r → ℝ := fun j ↦ (1 / delta) * μ j + 1
  let dinv : r → ℝ := fun j ↦ (d j)⁻¹
  have hμ_ge (j : r) : sigmaMin M ^ 2 ≤ μ j := sq_sigmaMin_le_eigenvalues_mul_transpose M j
  have hd_ge (j : r) : (sigmaMin M ^ 2 + delta) / delta ≤ d j := by
    dsimp [d]
    have h1 : (1 / delta) * sigmaMin M ^ 2 + 1 ≤ (1 / delta) * μ j + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hμ_ge j) (div_nonneg zero_le_one hdelta.le)) le_rfl
    have h2 : (sigmaMin M ^ 2 + delta) / delta = (1 / delta) * sigmaMin M ^ 2 + 1 := by
      field_simp [hdelta.ne']
    linarith
  have hmin_pos : 0 < (sigmaMin M ^ 2 + delta) / delta := by
    have : 0 < sigmaMin M ^ 2 + delta := by positivity
    positivity
  have hd_pos (j : r) : 0 < d j := lt_of_lt_of_le hmin_pos (hd_ge j)
  have hG_spec : M * Mᵀ = (U : Matrix r r ℝ) * diagonal μ * (star U : Matrix r r ℝ) := by
    rw [hG_eq]
    simpa [U, μ, Unitary.conjStarAlgAut_apply] using hG.spectral_theorem
  have hU_mul : (U : Matrix r r ℝ) * (star U : Matrix r r ℝ) = 1 :=
    Unitary.mul_star_self_of_mem U.2
  have hdiag1 : diagonal (fun _ : r ↦ (1 : ℝ)) = 1 := by
    ext i j; simp [diagonal, Matrix.one_apply]
  have hdiag_smul : (1 / delta) • diagonal μ = diagonal (fun j : r ↦ (1 / delta) * μ j) := by
    ext i j; simp [diagonal]
  have hC_spec : (1 / delta) • (M * Mᵀ) + 1 =
      (U : Matrix r r ℝ) * diagonal d * (star U : Matrix r r ℝ) := by
    calc (1 / delta) • (M * Mᵀ) + 1
        = (U : Matrix r r ℝ) * ((1 / delta) • diagonal μ) * (star U : Matrix r r ℝ) +
            (U : Matrix r r ℝ) * diagonal (fun _ : r ↦ (1 : ℝ)) * (star U : Matrix r r ℝ) := by
          rw [hG_spec, hdiag1, Matrix.mul_one, hU_mul]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = (U : Matrix r r ℝ) *
            (diagonal (fun j ↦ (1 / delta) * μ j) + diagonal (fun _ : r ↦ (1 : ℝ))) *
            (star U : Matrix r r ℝ) := by
          rw [hdiag_smul]; simp only [Matrix.mul_add, Matrix.add_mul]
      _ = (U : Matrix r r ℝ) * diagonal d * (star U : Matrix r r ℝ) := by
          rw [diagonal_add]
  have hddinv : diagonal d * diagonal dinv = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun j : r ↦ d j * dinv j) = fun _ ↦ 1 :=
      funext fun j ↦ mul_inv_cancel₀ (hd_pos j).ne'
    rw [h1, hdiag1]
  have hCinv_spec : ((1 / delta) • (M * Mᵀ) + 1)⁻¹ =
      (U : Matrix r r ℝ) * diagonal dinv * (star U : Matrix r r ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    calc ((1 / delta) • (M * Mᵀ) + 1) *
            ((U : Matrix r r ℝ) * diagonal dinv * (star U : Matrix r r ℝ))
        = (U : Matrix r r ℝ) * diagonal d * ((star U : Matrix r r ℝ) * (U : Matrix r r ℝ)) *
            diagonal dinv * (star U : Matrix r r ℝ) := by
          rw [hC_spec]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Unitary.star_mul_self_of_mem U.2, Matrix.mul_one,
            Matrix.mul_assoc _ (diagonal d) (diagonal dinv), hddinv, Matrix.mul_one, hU_mul]
  have hnorm_eq : ‖((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ = ‖dinv‖ := by
    rw [hCinv_spec, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  have hbound : ‖dinv‖ ≤ delta / (sigmaMin M ^ 2 + delta) := by
    have hpos_rhs : 0 ≤ delta / (sigmaMin M ^ 2 + delta) := by
      have : 0 < sigmaMin M ^ 2 + delta := by positivity
      positivity
    refine (pi_norm_le_iff_of_nonneg hpos_rhs).mpr fun j ↦ ?_
    dsimp [dinv]
    rw [abs_of_pos (inv_pos.mpr (hd_pos j))]
    calc (d j)⁻¹ ≤ (((sigmaMin M ^ 2 + delta) / delta))⁻¹ := inv_anti₀ hmin_pos (hd_ge j)
      _ = delta / (sigmaMin M ^ 2 + delta) := inv_div _ _
  have hle_one : delta / (sigmaMin M ^ 2 + delta) ≤ 1 := by
    have hdenom : 0 < sigmaMin M ^ 2 + delta := by positivity
    rw [div_le_one hdenom]
    linarith [sq_nonneg (sigmaMin M)]
  rw [hnorm_eq]
  exact ⟨hbound, hbound.trans hle_one⟩

/-- For positive definite $W \succ 0$, $\|(W^{1/2})^2\|_2 = \|W\|_2$ and
$\|W^{1/2}\|_2^2 = \|W\|_2$. -/
theorem norm_cfcSqrt_sq_eq_norm {r : Type*} [Fintype r] [DecidableEq r]
    {W : Matrix r r ℝ} (hW : W.PosDef) : ‖CFC.sqrt W‖ ^ 2 = ‖W‖ := by
  have hsymm : (CFC.sqrt W)ᴴ = CFC.sqrt W :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  calc ‖CFC.sqrt W‖ ^ 2 = ‖CFC.sqrt W‖ * ‖CFC.sqrt W‖ := sq _
    _ = ‖(CFC.sqrt W)ᴴ * CFC.sqrt W‖ := (l2_opNorm_conjTranspose_mul_self _).symm
    _ = ‖W‖ := by rw [hsymm, hsq]

/-- For positive definite $W \succ 0$, $\|(W^{1/2})^{-1}\|_2^2 = \|W^{-1}\|_2$. -/
theorem norm_inv_cfcSqrt_sq_eq_norm_inv {r : Type*} [Fintype r] [DecidableEq r]
    {W : Matrix r r ℝ} (hW : W.PosDef) : ‖(CFC.sqrt W)⁻¹‖ ^ 2 = ‖W⁻¹‖ := by
  have hinv : (CFC.sqrt W)⁻¹ = CFC.sqrt W⁻¹ := hW.posSemidef.inv_sqrt
  rw [hinv]
  exact norm_cfcSqrt_sq_eq_norm hW.inv

omit [Fintype D] [DecidableEq D] in
/-- **Subspace Rayleigh bound for the reduced weight inverse** (Appendix line 583):
for $W \succ 0$ and orthonormal-column $B$ ($B^\top B = I$),
$\|(B^\top W B)^{-1}\|_2 \le \|W^{-1}\|_2$. -/
theorem norm_inv_transpose_mul_posDef_mul_le [Nonempty d] {W : Matrix n n ℝ}
    {B : Matrix n d ℝ} (hW : W.PosDef) (hB : Bᵀ * B = 1) :
    ‖(Bᵀ * W * B)⁻¹‖ ≤ ‖W⁻¹‖ := by
  have hB_inj : Function.Injective B.mulVec := fun x y hxy ↦ by
    have h := congrArg (Bᵀ *ᵥ ·) hxy
    simpa [mulVec_mulVec, hB] using h
  set W_B := Bᵀ * W * B
  have hWB : W_B.PosDef := posDef_transpose_mul_posDef_mul hW hB_inj
  have hWBinv : W_B⁻¹.PosDef := hWB.inv
  let i₀ : Fin (Fintype.card d) := ⟨0, Fintype.card_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  let j₀ : d := e i₀
  have hnorm_WBinv : ‖W_B⁻¹‖ = hWBinv.isHermitian.eigenvalues j₀ := by
    rw [hWBinv.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
    simp only [Matrix.IsHermitian.eigenvalues, j₀, e, Equiv.symm_apply_apply]
    rfl
  let v : EuclideanSpace ℝ d := hWBinv.isHermitian.eigenvectorBasis j₀
  have hv_norm : ‖v‖ = 1 := hWBinv.isHermitian.eigenvectorBasis.norm_eq_one j₀
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    calc v.ofLp ⬝ᵥ v.ofLp = ⟪v, v⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      _ = 1 := by rw [hv_norm, one_pow]
  have heig : W_B⁻¹ *ᵥ v.ofLp = ‖W_B⁻¹‖ • v.ofLp := by
    rw [hnorm_WBinv]
    exact hWBinv.isHermitian.mulVec_eigenvectorBasis j₀
  have hdetWB : IsUnit W_B.det := (isUnit_iff_isUnit_det _).mp hWB.isUnit
  have hWBv : v.ofLp = ‖W_B⁻¹‖ • (W_B *ᵥ v.ofLp) := by
    have h := congrArg (W_B *ᵥ ·) heig
    rw [mulVec_mulVec, mul_nonsing_inv _ hdetWB, one_mulVec, mulVec_smul] at h
    exact h
  have hprod_one : ‖W_B⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp)) = 1 := by
    have h := congrArg (v.ofLp ⬝ᵥ ·) hWBv
    simpa [dotProduct_smul, smul_eq_mul, hv_dot] using h.symm
  let w : EuclideanSpace ℝ n := toEuclideanLin B v
  have hw_ofLp : w.ofLp = B *ᵥ v.ofLp := rfl
  have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
    have hnorm_w : ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hnorm_w, hw_ofLp, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hB, one_mulVec,
      hv_dot]
  have hW_sqrt_sq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hW_sqrt_symm : (CFC.sqrt W)ᵀ = CFC.sqrt W := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq]
  have hdet_sqrtW : IsUnit (CFC.sqrt W).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hpos := hW.det_pos
    rw [← hW_sqrt_sq, det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  let u : EuclideanSpace ℝ n := toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt W) w
  have hu_norm_sq : ‖u‖ ^ 2 = v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp) := by
    have hnorm_u : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hnorm_u, ofLp_toEuclideanCLM, hw_ofLp, dotProduct_mulVec, ← mulVec_transpose,
      hW_sqrt_symm, mulVec_mulVec, hW_sqrt_sq, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mulVec_mulVec, dotProduct_comm]
  have hw_rec : w = toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt W)⁻¹ u := by
    apply WithLp.ofLp_injective 2
    change w.ofLp = (CFC.sqrt W)⁻¹ *ᵥ (CFC.sqrt W *ᵥ w.ofLp)
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet_sqrtW, one_mulVec]
  have h1_le : 1 ≤ ‖W⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp)) := by
    have hle : ‖w‖ ≤ ‖(CFC.sqrt W)⁻¹‖ * ‖u‖ := by
      conv_lhs => rw [hw_rec]
      rw [← l2_opNorm_toEuclideanCLM (CFC.sqrt W)⁻¹]
      exact (toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt W)⁻¹).le_opNorm u
    have hsq := mul_self_le_mul_self (norm_nonneg w) hle
    calc 1 = ‖w‖ ^ 2 := hw_norm_sq.symm
      _ ≤ (‖(CFC.sqrt W)⁻¹‖ * ‖u‖) ^ 2 := by simpa [sq] using hsq
      _ = ‖(CFC.sqrt W)⁻¹‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
      _ = ‖W⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp)) := by
          rw [norm_inv_cfcSqrt_sq_eq_norm_inv hW, hu_norm_sq]
  calc ‖W_B⁻¹‖ = ‖W_B⁻¹‖ * 1 := (mul_one _).symm
    _ ≤ ‖W_B⁻¹‖ * (‖W⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp))) :=
        mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)
    _ = ‖W⁻¹‖ * (‖W_B⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp))) := by ring
    _ = ‖W⁻¹‖ := by rw [hprod_one, mul_one]

/-- For a square matrix `A : Matrix d d ℝ` and any vector
`u : EuclideanSpace ℝ d`, $\sigma_{\min}(A) \|u\|_2 \le \|A u\|_2$. -/
theorem sigmaMin_mul_norm_le_norm_toEuclideanLin (A : Matrix d d ℝ)
    (u : EuclideanSpace ℝ d) :
    sigmaMin A * ‖u‖ ≤ ‖toEuclideanLin A u‖ := by
  refine (toEuclideanLin A).singularValues_mul_norm_le_norm_apply ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]
  intro i hi
  exfalso
  apply hi
  have hlt : (i : ℕ) < Fintype.card d := by
    simpa [finrank_euclideanSpace] using i.isLt
  exact Nat.le_sub_one_of_lt hlt

/-- **Condition-number singular-value formula** (Section III.A, line 302): for every invertible
square matrix `W : Matrix d d ℝ` (`[Nonempty d]`),
$\kappa(W) = \|W\|_2 \|W^{-1}\|_2 = \sigma_{\max}(W) / \sigma_{\min}(W)$. -/
theorem l2CondNumber_eq_sigmaMax_div_sigmaMin [Nonempty d] {W : Matrix d d ℝ} (hW : IsUnit W) :
    W.l2CondNumber = sigmaMax W / sigmaMin W := by
  have hG : (W * Wᴴ).IsHermitian := isHermitian_mul_conjTranspose_self W
  let i_last : Fin (Fintype.card d) := ⟨Fintype.card d - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  let j_min : d := e i_last
  have heig_val : hG.eigenvalues j_min = sigmaMin W ^ 2 := by
    rw [sq_sigmaMin_eq_eigenvalues₀_last W]
    simp only [Matrix.IsHermitian.eigenvalues, j_min, e, Equiv.symm_apply_apply]
    rfl
  let v : EuclideanSpace ℝ d := hG.eigenvectorBasis j_min
  have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one j_min
  have heig_vec : (W * Wᵀ) *ᵥ v.ofLp = (sigmaMin W ^ 2) • v.ofLp := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← heig_val]
    exact hG.mulVec_eigenvectorBasis j_min
  let u : EuclideanSpace ℝ d := toEuclideanLin Wᵀ v
  have hu_norm_sq : ‖u‖ ^ 2 = sigmaMin W ^ 2 := by
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      calc v.ofLp ⬝ᵥ v.ofLp = ⟪v, v⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
        _ = 1 := by rw [hv_norm, one_pow]
    calc ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      _ = (Wᵀ *ᵥ v.ofLp) ⬝ᵥ (Wᵀ *ᵥ v.ofLp) := rfl
      _ = v.ofLp ⬝ᵥ ((W * Wᵀ) *ᵥ v.ofLp) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
            dotProduct_comm]
      _ = sigmaMin W ^ 2 := by rw [heig_vec, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  have hu_norm : ‖u‖ = sigmaMin W :=
    (sq_eq_sq₀ (norm_nonneg u) (sigmaMin_nonneg W)).mp hu_norm_sq
  have hdetW : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW
  have hdetWt : IsUnit Wᵀ.det := by rwa [det_transpose]
  have hσ_pos : 0 < sigmaMin W := by
    refine lt_of_le_of_ne (sigmaMin_nonneg W) fun h0 ↦ ?_
    have hu0 : u = 0 := norm_eq_zero.mp (hu_norm.trans h0.symm)
    have hv0 : v.ofLp = 0 := by
      calc v.ofLp = ((Wᵀ)⁻¹ * Wᵀ) *ᵥ v.ofLp := by rw [nonsing_inv_mul Wᵀ hdetWt, one_mulVec]
        _ = (Wᵀ)⁻¹ *ᵥ u.ofLp := by rw [← mulVec_mulVec]; rfl
        _ = 0 := by rw [hu0, WithLp.ofLp_zero, mulVec_zero]
    have hv1 : ‖v‖ = 0 := norm_eq_zero.mpr (WithLp.ofLp_injective 2 hv0)
    linarith
  have hinv_le : ‖W⁻¹‖ ≤ (sigmaMin W)⁻¹ := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun x ↦ ?_
    have hle := sigmaMin_mul_norm_le_norm_toEuclideanLin W (toEuclideanLin W⁻¹ x)
    have hcancel : toEuclideanLin W (toEuclideanLin W⁻¹ x) = x := by
      apply WithLp.ofLp_injective 2
      change W *ᵥ (W⁻¹ *ᵥ x.ofLp) = x.ofLp
      rw [mulVec_mulVec, mul_nonsing_inv W hdetW, one_mulVec]
    rw [hcancel] at hle
    have h1 : sigmaMin W * ‖toEuclideanCLM (n := d) (𝕜 := ℝ) W⁻¹ x‖ ≤ ‖x‖ := hle
    calc ‖toEuclideanCLM (n := d) (𝕜 := ℝ) W⁻¹ x‖
        = (sigmaMin W)⁻¹ * (sigmaMin W * ‖toEuclideanCLM (n := d) (𝕜 := ℝ) W⁻¹ x‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hσ_pos.ne', one_mul]
      _ ≤ (sigmaMin W)⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hσ_pos.le)
  have hle_inv : (sigmaMin W)⁻¹ ≤ ‖W⁻¹‖ := by
    have hrec : toEuclideanLin (Wᵀ)⁻¹ u = v := by
      apply WithLp.ofLp_injective 2
      change (Wᵀ)⁻¹ *ᵥ (Wᵀ *ᵥ v.ofLp) = v.ofLp
      rw [mulVec_mulVec, nonsing_inv_mul Wᵀ hdetWt, one_mulVec]
    have hnorm_tr : ‖(Wᵀ)⁻¹‖ = ‖W⁻¹‖ := by
      rw [← transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    have h1 : 1 ≤ ‖W⁻¹‖ * sigmaMin W := by
      have h := (Wᵀ)⁻¹.l2_opNorm_mulVec u
      have heq : (EuclideanSpace.equiv d ℝ).symm ((Wᵀ)⁻¹ *ᵥ u.ofLp) = v := hrec
      rw [heq, hv_norm, hnorm_tr, hu_norm] at h
      exact h
    calc (sigmaMin W)⁻¹ = 1 * (sigmaMin W)⁻¹ := (one_mul _).symm
      _ ≤ (‖W⁻¹‖ * sigmaMin W) * (sigmaMin W)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hσ_pos.le)
      _ = ‖W⁻¹‖ := by rw [mul_assoc, mul_inv_cancel₀ hσ_pos.ne', mul_one]
  have hinv_eq : ‖W⁻¹‖ = (sigmaMin W)⁻¹ := le_antisymm hinv_le hle_inv
  rw [W.l2CondNumber_def, ← sigmaMax_eq_norm, hinv_eq, div_eq_mul_inv]

/-- **Similarity comparison between $\sigma_{\min}(W_B S S^\top)$ and
$\sigma_{\min}^2(W_B^{1/2} S)$**: for $W_B \succ 0$ and any $S : \mathrm{Matrix}\ d\ D\ \mathbb{R}$
(`[Nonempty d]`),
$$\sigma_{\min}(W_B S S^\top) \le \sigma_{\min}^2(W_B^{1/2} S).$$ -/
theorem sigmaMin_mul_self_transpose_le_sq_sigmaMin_cfcSqrt_mul [Nonempty d]
    {W_B : Matrix d d ℝ} (hWB : W_B.PosDef) (S : Matrix d D ℝ) :
    sigmaMin (W_B * (S * Sᵀ)) ≤ sigmaMin (CFC.sqrt W_B * S) ^ 2 := by
  set M := CFC.sqrt W_B * S
  set G := M * Mᴴ
  have hG : G.IsHermitian := isHermitian_mul_conjTranspose_self M
  have hWB_sqrt_sq : CFC.sqrt W_B * CFC.sqrt W_B = W_B :=
    CFC.sqrt_mul_sqrt_self W_B hWB.posSemidef.nonneg
  have hWB_sqrt_symm : (CFC.sqrt W_B)ᵀ = CFC.sqrt W_B := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W_B)).isHermitian.eq]
  have hG_eq : G = CFC.sqrt W_B * (S * Sᵀ) * CFC.sqrt W_B := by
    calc M * Mᴴ = (CFC.sqrt W_B * S) * (Sᵀ * (CFC.sqrt W_B)ᵀ) := by
          rw [conjTranspose_eq_transpose_of_trivial, transpose_mul]
      _ = CFC.sqrt W_B * (S * Sᵀ) * CFC.sqrt W_B := by
          rw [hWB_sqrt_symm]; simp only [Matrix.mul_assoc]
  let i_last : Fin (Fintype.card d) := ⟨Fintype.card d - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  let j_min : d := e i_last
  have heig_val : hG.eigenvalues j_min = sigmaMin M ^ 2 := by
    rw [sq_sigmaMin_eq_eigenvalues₀_last M]
    simp only [Matrix.IsHermitian.eigenvalues, j_min, e, Equiv.symm_apply_apply]
    rfl
  let v : EuclideanSpace ℝ d := hG.eigenvectorBasis j_min
  have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one j_min
  have heig_vec : G *ᵥ v.ofLp = (sigmaMin M ^ 2) • v.ofLp := by
    rw [← heig_val]
    exact hG.mulVec_eigenvectorBasis j_min
  let u : EuclideanSpace ℝ d := toEuclideanLin (CFC.sqrt W_B) v
  have hdet_sqrt : IsUnit (CFC.sqrt W_B).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hpos := hWB.det_pos
    rw [← hWB_sqrt_sq, det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hv0 : v.ofLp = 0 := by
      calc v.ofLp = ((CFC.sqrt W_B)⁻¹ * CFC.sqrt W_B) *ᵥ v.ofLp := by
            rw [nonsing_inv_mul _ hdet_sqrt, one_mulVec]
        _ = (CFC.sqrt W_B)⁻¹ *ᵥ u.ofLp := by rw [← mulVec_mulVec]; rfl
        _ = 0 := by rw [hu0, WithLp.ofLp_zero, mulVec_zero]
    have hnorm0 : ‖v‖ = 0 := by
      rw [norm_eq_zero]
      exact WithLp.ofLp_injective 2 hv0
    linarith
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hAu : toEuclideanLin (W_B * (S * Sᵀ)) u = (sigmaMin M ^ 2) • u := by
    apply WithLp.ofLp_injective 2
    change (W_B * (S * Sᵀ)) *ᵥ (CFC.sqrt W_B *ᵥ v.ofLp) =
      (sigmaMin M ^ 2) • (CFC.sqrt W_B *ᵥ v.ofLp)
    have hmul : (W_B * (S * Sᵀ)) * CFC.sqrt W_B = CFC.sqrt W_B * G := by
      calc (W_B * (S * Sᵀ)) * CFC.sqrt W_B
          = (CFC.sqrt W_B * CFC.sqrt W_B) * (S * Sᵀ) * CFC.sqrt W_B := by rw [hWB_sqrt_sq]
        _ = CFC.sqrt W_B * G := by rw [hG_eq]; simp only [Matrix.mul_assoc]
    rw [mulVec_mulVec, hmul, ← mulVec_mulVec, heig_vec, mulVec_smul]
  have hle := sigmaMin_mul_norm_le_norm_toEuclideanLin (W_B * (S * Sᵀ)) u
  rw [hAu, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hle
  exact le_of_mul_le_mul_right hle hu_pos

/-- For any matrix `S : Matrix d D ℝ` (`[Nonempty d]`),
$\sigma_{\min}(S S^\top) = \sigma_{\min}^2(S)$. -/
theorem sigmaMin_mul_transpose_self_eq_sq [Nonempty d] (S : Matrix d D ℝ) :
    sigmaMin (S * Sᵀ) = sigmaMin S ^ 2 := by
  have hG : (S * Sᴴ).IsHermitian := isHermitian_mul_conjTranspose_self S
  have hSS : S * Sᵀ = S * Sᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
  have hlt : Fintype.card d - 1 < Fintype.card d := Nat.sub_lt Fintype.card_pos Nat.one_pos
  have hnonneg : 0 ≤ sigmaMin (S * Sᵀ) := sigmaMin_nonneg _
  refine (sq_eq_sq₀ hnonneg (sq_nonneg (sigmaMin S))).mp ?_
  rw [sq_sigmaMin_eq_eigenvalues₀_last (S * Sᵀ), sq_sigmaMin_eq_eigenvalues₀_last S]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  have hanti : Antitone (fun k : Fin (Fintype.card d) ↦ (hG.eigenvalues₀ k) ^ 2) := by
    intro a b hab
    have hnonneg_b : 0 ≤ hG.eigenvalues₀ b := by
      have h : hG.eigenvalues (e b) = hG.eigenvalues₀ b := by
        simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
      rw [← h]
      exact (posSemidef_self_mul_conjTranspose S).eigenvalues_nonneg (e b)
    exact pow_le_pow_left₀ hnonneg_b (hG.eigenvalues₀_antitone hab) 2
  have hbasis := (isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_mul_conjTranspose_self (S * Sᵀ))).eigenvalues_eq_of_eigenbasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := d))
    ((isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := d)))
    (μ := fun k ↦ (hG.eigenvalues₀ k) ^ 2) hanti
  have hfun := hbasis fun k ↦ by
    let j : d := e k
    have hk_eq : ((isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis
        (finrank_euclideanSpace (𝕜 := ℝ) (ι := d)) k) = hG.eigenvectorBasis j := by
      simp [Matrix.IsHermitian.eigenvectorBasis, j, e]
    have hval_eq : hG.eigenvalues₀ k = hG.eigenvalues j := by
      simp only [Matrix.IsHermitian.eigenvalues, j, e, Equiv.symm_apply_apply]
    rw [hk_eq, hval_eq]
    apply WithLp.ofLp_injective 2
    change ((S * Sᵀ) * (S * Sᵀ)ᴴ) *ᵥ (hG.eigenvectorBasis j).ofLp =
      (hG.eigenvalues j ^ 2) • (hG.eigenvectorBasis j).ofLp
    have hsymm : (S * Sᵀ)ᴴ = S * Sᵀ := by rw [hSS, hG.eq]
    rw [hsymm, hSS, ← mulVec_mulVec, hG.mulVec_eigenvectorBasis j, mulVec_smul,
      hG.mulVec_eigenvectorBasis j, smul_smul, sq]
  exact congrFun hfun ⟨Fintype.card d - 1, hlt⟩

end SpectralHelpers

end Papers.arxiv_2604_00900
