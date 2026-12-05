module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zeng, Houde Liu, Kurunathan
   Ratnavelu, "A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive
   Results", arXiv:2608.15558, https://arxiv.org/abs/2608.15558. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2608_15558.Defs
public import Papers.arxiv_2608_15558.BestConstants
public import Papers.arxiv_2608_15558.P4Scalar
public import Papers.arxiv_2608_15558.RankOneOuter

import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Papers.arxiv_2608_15558.RankOneGram
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Full Two-Matrix Schatten-4 Bound (`m = 2, p = 4`) for arXiv:2608.15558

This module formalizes the full `m = 2, p = 4` positive theorem (`thm:p4`) and its sharpness
and orthogonal direct-sum equality family for `arXiv:2608.15558`.

## Main declarations

- **Unitary polar factorization and Schatten trace identities**:
  `Papers.arxiv_2608_15558.exists_unitary_mul_abs`,
  `Papers.arxiv_2608_15558.schattenNorm_four_pow_four_eq_re_trace`,
  `Papers.arxiv_2608_15558.schattenNorm_four_pow_four_eq_schattenNorm_two_sq`,
  `Papers.arxiv_2608_15558.schattenNorm_four_pow_four_of_posSemidef`,
  `Papers.arxiv_2608_15558.schattenNorm_two_eq_sqrt_re_trace_mul_conjTranspose`,
  `Papers.arxiv_2608_15558.schattenNorm_two_mul_unitary`,
  `Papers.arxiv_2608_15558.schattenNorm_two_unitary_mul`.
- **Numerator and denominator estimates**:
  `Papers.arxiv_2608_15558.re_trace_sq_mul_sq_le_sqrt_mul_sqrt`,
  `Papers.arxiv_2608_15558.schattenNorm_four_add_pow_four_le`,
  `Papers.arxiv_2608_15558.re_trace_add_pow_four_eq`,
  `Papers.arxiv_2608_15558.two_mul_re_trace_sq_mul_sq_le`,
  `Papers.arxiv_2608_15558.re_trace_sq_mul_sq_sq_le`,
  `Papers.arxiv_2608_15558.re_trace_add_pow_four_ge_of_pos`,
  `Papers.arxiv_2608_15558.schattenNorm_four_add_pow_four_le_p4Phi`.
- **Main theorem, sharpness, and direct-sum extremals**:
  `Papers.arxiv_2608_15558.schattenNorm_add_pow_four_le_tangZhangConst`,
  `Papers.arxiv_2608_15558.schattenNorm_add_pow_four_le_tangZhangRoot`,
  `Papers.arxiv_2608_15558.schattenNorm_add_le_tangZhangConst`,
  `Papers.arxiv_2608_15558.exists_p4_extremal`,
  `Papers.arxiv_2608_15558.schattenAbsConstFixed_four_two`,
  `Papers.arxiv_2608_15558.schattenAbsConst_four_two`,
  `Papers.arxiv_2608_15558.exists_p4_extremal_direct_sum`.

## Source correspondence

Corresponds to Theorem `thm:p4` in Section 1 and Section 4
(`\label{sec:p4}`, equations `\label{eq:p4-numerator}`–`\label{eq:f-constant}`, plus the
orthogonal direct-sum remark) of `paper.tex` (`arXiv:2608.15558`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15558

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

/-! ### Unitary Polar Factorization and Schatten-4 / Schatten-2 Identities -/

section PolarAndSchattenIdentities

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Unitary polar factorization** for finite square matrices over `RCLike`: every matrix `A`
factors as `U * CFC.abs A` for some `U : unitaryGroup ι 𝕜`. -/
theorem exists_unitary_mul_abs (A : Matrix ι ι 𝕜) :
    ∃ U : unitaryGroup ι 𝕜, A = (U : Matrix ι ι 𝕜) * CFC.abs A := by
  let e : Fin (Fintype.card ι) ≃ ι :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let b₀ := EuclideanSpace.basisFun ι 𝕜
  let b := b₀.reindex e.symm
  obtain ⟨U₀, V₀, hA⟩ :=
    A.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp b
  obtain ⟨W, hW⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U₀
  obtain ⟨V₁, hV₁⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective V₀
  let σ : ι → ℝ := fun i ↦ A.toEuclideanLin.singularValues (e.symm i)
  let D : Matrix ι ι 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  have hD_lin : Matrix.toLin b.toBasis b.toBasis
      (diagonal fun k ↦ (A.toEuclideanLin.singularValues k : 𝕜)) = D.toEuclideanLin := by
    refine b₀.toBasis.ext fun i ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, show b₀ i = b (e.symm i) by simp [b],
      Matrix.toLin_diagonal_apply_self, show b (e.symm i) = b₀ i by simp [b],
      toEuclideanLin_eq_toLin_orthonormal, ← OrthonormalBasis.coe_toBasis (b := b₀)]
    exact (Matrix.toLin_diagonal_apply_self b₀ (fun j ↦ (σ j : 𝕜)) i).symm
  have hW_lin : (W : Matrix ι ι 𝕜).toEuclideanLin =
      (U₀ : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) := by
    rw [← hW]; ext x; simp [UnitaryGroup.toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_apply]
  have hV_lin : (V₁ : Matrix ι ι 𝕜).toEuclideanLin =
      (V₀ : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) := by
    rw [← hV₁]; ext x
    simp [UnitaryGroup.toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_apply]
  have hA_mat : A = (W : Matrix ι ι 𝕜) * D * (V₁ : Matrix ι ι 𝕜) := by
    apply toEuclideanLin.injective
    rw [hA, hD_lin, ← hW_lin, ← hV_lin]
    simp only [toEuclideanLin_eq_toLin_orthonormal]
    rw [Matrix.toLin_mul b₀.toBasis b₀.toBasis b₀.toBasis,
      Matrix.toLin_mul b₀.toBasis b₀.toBasis b₀.toBasis, LinearMap.comp_assoc]
  let V : unitaryGroup ι 𝕜 := star V₁
  have hV_coe : (V : Matrix ι ι 𝕜) = (V₁ : Matrix ι ι 𝕜)ᴴ := rfl
  have hV_star : (V : Matrix ι ι 𝕜)ᴴ = (V₁ : Matrix ι ι 𝕜) := by
    rw [hV_coe, conjTranspose_conjTranspose]
  let P : Matrix ι ι 𝕜 := (V : Matrix ι ι 𝕜) * D * (V : Matrix ι ι 𝕜)ᴴ
  have hD_herm : D.IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [D, hij]
  have hD_half : D = diagonal (fun i ↦ (√(σ i) : 𝕜)) * diagonal (fun i ↦ (√(σ i) : 𝕜)) := by
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (A.toEuclideanLin.singularValues_nonneg _)]
  have hP_psd : P.PosSemidef := by
    let Q : Matrix ι ι 𝕜 := diagonal (fun i ↦ (√(σ i) : 𝕜)) * (V : Matrix ι ι 𝕜)ᴴ
    have hPQ : P = Qᴴ * Q := by
      have hdiag : (diagonal fun i ↦ (√(σ i) : 𝕜))ᴴ = diagonal fun i ↦ (√(σ i) : 𝕜) := by
        rw [diagonal_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [hij]
      calc P = (V : Matrix ι ι 𝕜) * (diagonal (fun i ↦ (√(σ i) : 𝕜)) *
              diagonal (fun i ↦ (√(σ i) : 𝕜))) * (V : Matrix ι ι 𝕜)ᴴ := by rw [← hD_half]
        _ = Qᴴ * Q := by
            simp only [Q, conjTranspose_mul, conjTranspose_conjTranspose, hdiag, Matrix.mul_assoc]
    exact hPQ ▸ posSemidef_conjTranspose_mul_self Q
  have hWW : (W : Matrix ι ι 𝕜)ᴴ * (W : Matrix ι ι 𝕜) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self W
  have hVV : (V : Matrix ι ι 𝕜)ᴴ * (V : Matrix ι ι 𝕜) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hP_sq : Aᴴ * A = P * P := by
    calc Aᴴ * A = ((V : Matrix ι ι 𝕜) * D * (W : Matrix ι ι 𝕜)ᴴ) *
            ((W : Matrix ι ι 𝕜) * D * (V : Matrix ι ι 𝕜)ᴴ) := by
          rw [hA_mat, conjTranspose_mul, conjTranspose_mul, hD_herm.eq, ← hV_coe, hV_star]
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix ι ι 𝕜) * D * ((W : Matrix ι ι 𝕜)ᴴ * (W : Matrix ι ι 𝕜)) * D *
            (V : Matrix ι ι 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (V : Matrix ι ι 𝕜) * D * ((V : Matrix ι ι 𝕜)ᴴ * (V : Matrix ι ι 𝕜)) * D *
            (V : Matrix ι ι 𝕜)ᴴ := by rw [hWW, hVV]
      _ = P * P := by simp only [P, Matrix.mul_assoc]
  have habs : CFC.abs A = P := by
    rw [CFC.abs, star_eq_conjTranspose, hP_sq]
    exact CFC.sqrt_mul_self P hP_psd.nonneg
  refine ⟨W * V₁, ?_⟩
  have hV_mul : (V₁ : Matrix ι ι 𝕜) * (V : Matrix ι ι 𝕜) = 1 := by
    simpa [V, star_eq_conjTranspose] using Unitary.coe_mul_star_self V₁
  calc A = (W : Matrix ι ι 𝕜) * D * (V₁ : Matrix ι ι 𝕜) := hA_mat
    _ = (W : Matrix ι ι 𝕜) * ((V₁ : Matrix ι ι 𝕜) * (V : Matrix ι ι 𝕜)) * D *
          (V : Matrix ι ι 𝕜)ᴴ := by rw [hV_mul, Matrix.mul_one, hV_star]
    _ = ((W : Matrix ι ι 𝕜) * (V₁ : Matrix ι ι 𝕜)) * P := by simp only [P, Matrix.mul_assoc]
    _ = ((W * V₁ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜) * CFC.abs A := by rw [habs]; rfl

/-- Schatten-4 trace identity `schattenNorm 4 A ^ 4 = re Tr(|A|^4)`. -/
theorem schattenNorm_four_pow_four_eq_re_trace (A : Matrix ι ι 𝕜) :
    schattenNorm 4 A ^ 4 = RCLike.re (((CFC.abs A) ^ 4).trace) := by
  have h := schattenNorm_rpow_of_posSemidef (posSemidef_abs A) (by norm_num : (0 : ℝ) < 4)
  rw [schattenNorm_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    CFC.rpow_natCast (CFC.abs A) 4 (CFC.abs_nonneg A)] at h
  exact h

/-- Reduction `schattenNorm 4 A ^ 4 = schattenNorm 2 (A * Aᴴ) ^ 2`. -/
theorem schattenNorm_four_pow_four_eq_schattenNorm_two_sq (A : Matrix ι ι 𝕜) :
    schattenNorm 4 A ^ 4 = schattenNorm 2 (A * Aᴴ) ^ 2 := by
  have h := schattenNorm_conjTranspose_mul_self (by norm_num : (0 : ℝ) < 2) Aᴴ
  rw [conjTranspose_conjTranspose, show (2 * 2 : ℝ) = 4 by norm_num,
    schattenNorm_conjTranspose (by norm_num : (0 : ℝ) < 4)] at h
  rw [h, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]

/-- For positive semidefinite `H`, `schattenNorm 4 H ^ 4 = re Tr(H * H * H * H)`. -/
theorem schattenNorm_four_pow_four_of_posSemidef {H : Matrix ι ι 𝕜} (hH : H.PosSemidef) :
    schattenNorm 4 H ^ 4 = RCLike.re (H * H * H * H).trace := by
  rw [schattenNorm_four_pow_four_eq_re_trace, abs_of_posSemidef hH]
  simp only [pow_succ, pow_zero, Matrix.one_mul]

/-- Hilbert-Schmidt norm identity `schattenNorm 2 X = √(re Tr(X * Xᴴ))`. -/
theorem schattenNorm_two_eq_sqrt_re_trace_mul_conjTranspose (X : Matrix ι ι 𝕜) :
    schattenNorm 2 X = √(RCLike.re (X * Xᴴ).trace) := by
  have h := schattenNorm_two_sq_eq_re_trace_conjTranspose_mul Xᴴ
  rw [conjTranspose_conjTranspose, schattenNorm_conjTranspose (by norm_num : (0 : ℝ) < 2)] at h
  rw [← h, Real.sqrt_sq (schattenNorm_nonneg 2 X)]

/-- Right unitary invariance of `schattenNorm 2`. -/
theorem schattenNorm_two_mul_unitary (X : Matrix ι ι 𝕜) (W : unitaryGroup ι 𝕜) :
    schattenNorm 2 (X * (W : Matrix ι ι 𝕜)) = schattenNorm 2 X :=
  Matrix.schattenNorm_mul_unitary 2 X W

/-- Left unitary invariance of `schattenNorm 2`. -/
theorem schattenNorm_two_unitary_mul (W : unitaryGroup ι 𝕜) (X : Matrix ι ι 𝕜) :
    schattenNorm 2 ((W : Matrix ι ι 𝕜) * X) = schattenNorm 2 X :=
  Matrix.schattenNorm_unitary_mul 2 W X

end PolarAndSchattenIdentities

/-! ### Numerator and Denominator Estimates -/

section NumeratorAndDenominator

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

private lemma trace_cycle4 (A B C D : Matrix ι ι 𝕜) :
    (A * B * C * D).trace = (D * A * B * C).trace := by
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma posSemidef_mul_self {H : Matrix ι ι 𝕜} (hH : H.PosSemidef) :
    (H * H).PosSemidef := by
  simpa only [hH.isHermitian.eq] using posSemidef_conjTranspose_mul_self H

private lemma re_trace_pow_four_nonneg {H : Matrix ι ι 𝕜} (hH : H.PosSemidef) :
    0 ≤ RCLike.re (H * H * H * H).trace := by
  classical
  rw [← schattenNorm_four_pow_four_of_posSemidef hH]
  positivity

private lemma re_trace_sq_mul_sq_nonneg {H K : Matrix ι ι 𝕜}
    (hH : H.PosSemidef) (hK : K.PosSemidef) :
    0 ≤ RCLike.re (H * H * K * K).trace := by
  simpa only [Matrix.mul_assoc] using
    (posSemidef_mul_self hH).re_trace_mul_nonneg (posSemidef_mul_self hK)

private lemma schattenNorm_two_mul_self [DecidableEq ι] {H : Matrix ι ι 𝕜}
    (hH : H.PosSemidef) :
    schattenNorm 2 (H * H) = √(RCLike.re (H * H * H * H).trace) := by
  rw [schattenNorm_two_eq_sqrt_re_trace_mul_conjTranspose, conjTranspose_mul,
    hH.isHermitian.eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Hilbert-Schmidt Cauchy-Schwarz bound `re Tr(H^2 K^2) ≤ √(re Tr(H^4)) * √(re Tr(K^4))`. -/
theorem re_trace_sq_mul_sq_le_sqrt_mul_sqrt {H K : Matrix ι ι 𝕜}
    (hH : H.PosSemidef) (hK : K.PosSemidef) :
    RCLike.re (H * H * K * K).trace ≤
      √(RCLike.re (H * H * H * H).trace) * √(RCLike.re (K * K * K * K).trace) := by
  classical
  calc RCLike.re (H * H * K * K).trace
      ≤ ‖((H * H) * (K * K)).trace‖ := by rw [Matrix.mul_assoc]; exact RCLike.re_le_norm _
    _ ≤ schattenNorm 1 ((H * H) * (K * K)) := Matrix.norm_trace_le_schattenNorm_one _
    _ ≤ schattenNorm 2 (H * H) * schattenNorm 2 (K * K) :=
        Matrix.schattenNorm_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
    _ = √(RCLike.re (H * H * H * H).trace) * √(RCLike.re (K * K * K * K).trace) := by
        rw [schattenNorm_two_mul_self hH, schattenNorm_two_mul_self hK]

/-- Numerator estimate `\eqref{eq:p4-numerator}`:
`‖H + W K‖_4^4 ≤ (√a + √b + 2 √d)^2`. -/
theorem schattenNorm_four_add_pow_four_le [DecidableEq ι] {H K : Matrix ι ι 𝕜}
    (hH : H.PosSemidef) (hK : K.PosSemidef) (W : unitaryGroup ι 𝕜) :
    schattenNorm 4 (H + (W : Matrix ι ι 𝕜) * K) ^ 4 ≤
      (√(RCLike.re (H * H * H * H).trace) + √(RCLike.re (K * K * K * K).trace) +
        2 * √(RCLike.re (H * H * K * K).trace)) ^ 2 := by
  let S := H + (W : Matrix ι ι 𝕜) * K
  let Ws : unitaryGroup ι 𝕜 := star W
  have hWs : (Ws : Matrix ι ι 𝕜) = (W : Matrix ι ι 𝕜)ᴴ := rfl
  have hSSh : S * Sᴴ =
      H * H + H * K * (Ws : Matrix ι ι 𝕜) + (W : Matrix ι ι 𝕜) * (K * H) +
        (W : Matrix ι ι 𝕜) * (K * K) * (Ws : Matrix ι ι 𝕜) := by
    simp only [S, conjTranspose_add, conjTranspose_mul, hH.isHermitian.eq, hK.isHermitian.eq,
      hWs, add_mul, mul_add, Matrix.mul_assoc]
    abel
  have hnHK_sq : schattenNorm 2 (H * K) = √(RCLike.re (H * H * K * K).trace) := by
    rw [schattenNorm_two_eq_sqrt_re_trace_mul_conjTranspose, conjTranspose_mul,
      hH.isHermitian.eq, hK.isHermitian.eq]
    congr 2; rw [← Matrix.mul_assoc, trace_cycle4, Matrix.mul_assoc, Matrix.mul_assoc]
  have hnHK2 : schattenNorm 2 ((W : Matrix ι ι 𝕜) * (K * H)) =
      √(RCLike.re (H * H * K * K).trace) := by
    rw [schattenNorm_two_unitary_mul,
      show K * H = (H * K)ᴴ by rw [conjTranspose_mul, hH.isHermitian.eq, hK.isHermitian.eq],
      schattenNorm_conjTranspose (by norm_num : (0 : ℝ) < 2), hnHK_sq]
  have h2_le : schattenNorm 2 (S * Sᴴ) ≤
      √(RCLike.re (H * H * H * H).trace) + √(RCLike.re (K * K * K * K).trace) +
        2 * √(RCLike.re (H * H * K * K).trace) := by
    rw [hSSh]
    have h1 := schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 2)
      (H * H + H * K * (Ws : Matrix ι ι 𝕜) + (W : Matrix ι ι 𝕜) * (K * H))
      ((W : Matrix ι ι 𝕜) * (K * K) * (Ws : Matrix ι ι 𝕜))
    have h2 := schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 2)
      (H * H + H * K * (Ws : Matrix ι ι 𝕜)) ((W : Matrix ι ι 𝕜) * (K * H))
    have h3 := schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 2)
      (H * H) (H * K * (Ws : Matrix ι ι 𝕜))
    rw [schattenNorm_two_mul_unitary, schattenNorm_two_unitary_mul,
      schattenNorm_two_mul_self hK] at h1
    rw [schattenNorm_two_mul_unitary, hnHK_sq, schattenNorm_two_mul_self hH] at h3
    linarith [hnHK2]
  rw [schattenNorm_four_pow_four_eq_schattenNorm_two_sq S]
  exact pow_le_pow_left₀ (schattenNorm_nonneg 2 _) h2_le 2

/-- Noncommutative cyclic expansion `\eqref{eq:p4-expansion}`:
`re Tr((H + K)^4) = a + b + 4 (e + f) + 4 d + 2 g`. -/
theorem re_trace_add_pow_four_eq (H K : Matrix ι ι 𝕜) :
    RCLike.re ((H + K) * (H + K) * (H + K) * (H + K)).trace =
      RCLike.re (H * H * H * H).trace + RCLike.re (K * K * K * K).trace +
        4 * (RCLike.re (H * H * H * K).trace + RCLike.re (H * K * K * K).trace) +
        4 * RCLike.re (H * H * K * K).trace + 2 * RCLike.re (H * K * H * K).trace := by
  have hexp : (H + K) * (H + K) * (H + K) * (H + K) =
      H * H * H * H + H * H * H * K + H * H * K * H + H * H * K * K +
      H * K * H * H + H * K * H * K + H * K * K * H + H * K * K * K +
      K * H * H * H + K * H * H * K + K * H * K * H + K * H * K * K +
      K * K * H * H + K * K * H * K + K * K * K * H + K * K * K * K := by
    simp only [add_mul, mul_add, Matrix.mul_assoc]; abel
  rw [hexp]
  simp only [trace_add, map_add,
    show (H * H * K * H).trace = (H * H * H * K).trace from trace_cycle4 H H K H,
    show (H * K * H * H).trace = (H * H * H * K).trace by rw [trace_cycle4, trace_cycle4],
    show (K * H * H * H).trace = (H * H * H * K).trace by
      rw [trace_cycle4, trace_cycle4, trace_cycle4],
    show (H * K * K * H).trace = (H * H * K * K).trace from trace_cycle4 H K K H,
    show (K * K * H * H).trace = (H * H * K * K).trace by rw [trace_cycle4, trace_cycle4],
    show (K * H * H * K).trace = (H * H * K * K).trace by
      rw [trace_cycle4, trace_cycle4, trace_cycle4],
    show (K * H * K * H).trace = (H * K * H * K).trace from trace_cycle4 K H K H,
    show (K * K * K * H).trace = (H * K * K * K).trace from trace_cycle4 K K K H,
    show (K * K * H * K).trace = (H * K * K * K).trace by rw [trace_cycle4, trace_cycle4],
    show (K * H * K * K).trace = (H * K * K * K).trace by
      rw [trace_cycle4, trace_cycle4, trace_cycle4]]
  ring

/-- Nonnegative mixed-trace bound `\eqref{eq:p4-positive}`: `2 d ≤ e + f`. -/
theorem two_mul_re_trace_sq_mul_sq_le {H K : Matrix ι ι 𝕜}
    (hH : H.PosSemidef) (hK : K.PosSemidef) :
    2 * RCLike.re (H * H * K * K).trace ≤
      RCLike.re (H * H * H * K).trace + RCLike.re (H * K * K * K).trace := by
  classical
  let Z : Matrix ι ι 𝕜 := CFC.sqrt H * (H - K) * CFC.sqrt K
  have hSh : (CFC.sqrt H)ᴴ = CFC.sqrt H :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hSk : (CFC.sqrt K)ᴴ = CFC.sqrt K :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
  have hHK : (H - K)ᴴ = H - K := (hH.isHermitian.sub hK.isHermitian).eq
  have hZZ : Zᴴ * Z = CFC.sqrt K * ((H - K) * H * (H - K)) * CFC.sqrt K := by
    calc Zᴴ * Z = CFC.sqrt K * ((H - K) * (CFC.sqrt H * CFC.sqrt H) * (H - K)) * CFC.sqrt K := by
          simp only [Z, conjTranspose_mul, hSh, hSk, hHK, Matrix.mul_assoc]
      _ = CFC.sqrt K * ((H - K) * H * (H - K)) * CFC.sqrt K := by
          rw [CFC.sqrt_mul_sqrt_self H hH.nonneg]
  have hexp : (H - K) * H * (H - K) * K =
      H * H * H * K - H * H * K * K - K * H * H * K + K * H * K * K := by
    simp only [sub_mul, mul_sub, Matrix.mul_assoc]; abel
  have hnonneg : 0 ≤ RCLike.re (Zᴴ * Z).trace := re_trace_conjTranspose_mul_self_nonneg Z
  rw [hZZ, hK.trace_sqrt_mul_mul_sqrt, hexp, trace_add, trace_sub, trace_sub,
    show (K * H * H * K).trace = (H * H * K * K).trace by
      rw [trace_cycle4, trace_cycle4, trace_cycle4],
    show (K * H * K * K).trace = (H * K * K * K).trace by
      rw [trace_cycle4, trace_cycle4, trace_cycle4],
    map_add, map_sub, map_sub] at hnonneg
  linarith

/-- Multiplicative three-factor Schatten Hölder lower bound `\eqref{eq:g-lower}`:
`d ^ 2 ≤ √(a * b) * g`. -/
theorem re_trace_sq_mul_sq_sq_le {H K : Matrix ι ι 𝕜}
    (hH : H.PosSemidef) (hK : K.PosSemidef) :
    RCLike.re (H * H * K * K).trace ^ 2 ≤
      √(RCLike.re (H * H * H * H).trace * RCLike.re (K * K * K * K).trace) *
        RCLike.re (H * K * H * K).trace := by
  classical
  let sH := CFC.sqrt H
  let sK := CFC.sqrt K
  let M := sH * sK
  have hsHh : sHᴴ = sH := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hsKh : sKᴴ = sK := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
  have hHK_fac : H * K = sH * (M * sK) := by
    calc H * K = (sH * sH) * (sK * sK) := by
          rw [CFC.sqrt_mul_sqrt_self H hH.nonneg, CFC.sqrt_mul_sqrt_self K hK.nonneg]
      _ = sH * (M * sK) := by simp only [M, Matrix.mul_assoc]
  have hnorm_le : schattenNorm 2 (H * K) ≤
      schattenNorm 8 sH * schattenNorm 4 M * schattenNorm 8 sK := by
    rw [hHK_fac]
    have h1 := Matrix.schattenNorm_mul_le (by norm_num : (0 : ℝ) < 8)
      (by norm_num : (0 : ℝ) < 8 / 3) (by norm_num : (0 : ℝ) < 2) (by norm_num) sH (M * sK)
    have h2 := Matrix.schattenNorm_mul_le (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) < 8 / 3) (by norm_num) M sK
    calc schattenNorm 2 (sH * (M * sK)) ≤ schattenNorm 8 sH * schattenNorm (8 / 3) (M * sK) := h1
      _ ≤ schattenNorm 8 sH * (schattenNorm 4 M * schattenNorm 8 sK) :=
          mul_le_mul_of_nonneg_left h2 (schattenNorm_nonneg 8 sH)
      _ = schattenNorm 8 sH * schattenNorm 4 M * schattenNorm 8 sK := by ring
  have hpow : schattenNorm 2 (H * K) ^ 4 ≤
      schattenNorm 8 sH ^ 4 * schattenNorm 8 sK ^ 4 * schattenNorm 4 M ^ 4 := by
    calc schattenNorm 2 (H * K) ^ 4
        ≤ (schattenNorm 8 sH * schattenNorm 4 M * schattenNorm 8 sK) ^ 4 :=
          pow_le_pow_left₀ (schattenNorm_nonneg 2 _) hnorm_le 4
      _ = schattenNorm 8 sH ^ 4 * schattenNorm 8 sK ^ 4 * schattenNorm 4 M ^ 4 := by ring
  have hd_lhs : schattenNorm 2 (H * K) ^ 4 = RCLike.re (H * H * K * K).trace ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
      conjTranspose_mul, hH.isHermitian.eq, hK.isHermitian.eq]
    congr 2
    rw [← Matrix.mul_assoc, trace_cycle4, trace_cycle4, trace_cycle4, Matrix.mul_assoc,
      Matrix.mul_assoc]
  have h8 {X : Matrix ι ι 𝕜} (hX : X.PosSemidef) :
      schattenNorm 8 (CFC.sqrt X) ^ 4 = √(RCLike.re (X * X * X * X).trace) := by
    have hXh : (CFC.sqrt X)ᴴ = CFC.sqrt X :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
    have h4 := schattenNorm_conjTranspose_mul_self (by norm_num : (0 : ℝ) < 4) (CFC.sqrt X)
    rw [hXh, CFC.sqrt_mul_sqrt_self X hX.nonneg, show (2 * 4 : ℝ) = 8 by norm_num] at h4
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← h4,
      ← Real.sqrt_sq (pow_nonneg (schattenNorm_nonneg 4 X) 2),
      ← pow_mul, show 2 * 2 = 4 by rfl, schattenNorm_four_pow_four_of_posSemidef hX]
  have hM_pow : schattenNorm 4 M ^ 4 = RCLike.re (H * K * H * K).trace := by
    have h2 := schattenNorm_conjTranspose_mul_self (by norm_num : (0 : ℝ) < 2) M
    rw [show (2 * 2 : ℝ) = 4 by norm_num] at h2
    have hMM : Mᴴ * M = sK * H * sK := by
      calc Mᴴ * M = sK * (sH * sH) * sK := by
            simp only [M, conjTranspose_mul, hsHh, hsKh, Matrix.mul_assoc]
        _ = sK * H * sK := by rw [CFC.sqrt_mul_sqrt_self H hH.nonneg]
    have hMM_herm : (Mᴴ * M)ᴴ = Mᴴ * M := (isHermitian_conjTranspose_mul_self M).eq
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← h2,
      schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hMM_herm, hMM,
      hK.trace_sqrt_mul_mul_sqrt_mul_self H]
  rw [hd_lhs, h8 hH, h8 hK, hM_pow,
    ← Real.sqrt_mul (re_trace_pow_four_nonneg hH) (RCLike.re (K * K * K * K).trace)] at hpow
  exact hpow

/-- Denominator lower bound `\eqref{eq:p4-denominator}` for `0 < a` and `0 < b`. -/
theorem re_trace_add_pow_four_ge_of_pos {H K : Matrix ι ι 𝕜}
    (hH : H.PosSemidef) (hK : K.PosSemidef)
    (ha : 0 < RCLike.re (H * H * H * H).trace)
    (hb : 0 < RCLike.re (K * K * K * K).trace) :
    RCLike.re (H * H * H * H).trace + RCLike.re (K * K * K * K).trace +
        12 * RCLike.re (H * H * K * K).trace +
        2 * RCLike.re (H * H * K * K).trace ^ 2 /
          √(RCLike.re (H * H * H * H).trace * RCLike.re (K * K * K * K).trace) ≤
      RCLike.re ((H + K) * (H + K) * (H + K) * (H + K)).trace := by
  have h1 := two_mul_re_trace_sq_mul_sq_le hH hK
  have h2 := re_trace_sq_mul_sq_sq_le hH hK
  have hsqrt_pos : 0 < √(RCLike.re (H * H * H * H).trace * RCLike.re (K * K * K * K).trace) :=
    Real.sqrt_pos.mpr (mul_pos ha hb)
  have hg : 2 * RCLike.re (H * H * K * K).trace ^ 2 /
      √(RCLike.re (H * H * H * H).trace * RCLike.re (K * K * K * K).trace) ≤
        2 * RCLike.re (H * K * H * K).trace := by rw [div_le_iff₀ hsqrt_pos]; linarith
  rw [re_trace_add_pow_four_eq]; linarith

/-- Rational reduction `\eqref{eq:Phi}`: for `0 < a` and `0 < b`,
`‖H + W K‖_4^4 ≤ p4Phi z s * re Tr((H + K)^4)` with `2 ≤ z` and `0 ≤ s`. -/
theorem schattenNorm_four_add_pow_four_le_p4Phi [DecidableEq ι] {H K : Matrix ι ι 𝕜}
    (hH : H.PosSemidef) (hK : K.PosSemidef) (W : unitaryGroup ι 𝕜)
    (ha : 0 < RCLike.re (H * H * H * H).trace)
    (hb : 0 < RCLike.re (K * K * K * K).trace) :
    let a := RCLike.re (H * H * H * H).trace
    let b := RCLike.re (K * K * K * K).trace
    let d := RCLike.re (H * H * K * K).trace
    let A₀ := √a
    let B₀ := √b
    let z := (A₀ + B₀) / √(A₀ * B₀)
    let s := √(d / (A₀ * B₀))
    2 ≤ z ∧ 0 ≤ s ∧
      schattenNorm 4 (H + (W : Matrix ι ι 𝕜) * K) ^ 4 ≤
        p4Phi z s * RCLike.re ((H + K) * (H + K) * (H + K) * (H + K)).trace := by
  intro a b d A₀ B₀ z s
  have hA₀ : 0 < A₀ := Real.sqrt_pos.mpr ha
  have hB₀ : 0 < B₀ := Real.sqrt_pos.mpr hb
  have hAB : 0 < A₀ * B₀ := mul_pos hA₀ hB₀
  have hrAB : 0 < √(A₀ * B₀) := Real.sqrt_pos.mpr hAB
  have hd : 0 ≤ d := re_trace_sq_mul_sq_nonneg hH hK
  have hz : 2 ≤ z := by
    dsimp only [z]; rw [le_div_iff₀ hrAB]
    nlinarith [sq_nonneg (√A₀ - √B₀), Real.sq_sqrt hA₀.le, Real.sq_sqrt hB₀.le,
      Real.sqrt_mul hA₀.le B₀]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨hz, hs0, ?_⟩
  have hnum_eq : A₀ + B₀ + 2 * √d = √(A₀ * B₀) * (z + 2 * s) := by
    have hs_mul : s * √(A₀ * B₀) = √d := by
      dsimp only [s]; rw [← Real.sqrt_mul (div_nonneg hd hAB.le), div_mul_cancel₀ d hAB.ne']
    linarith [div_mul_cancel₀ (A₀ + B₀) hrAB.ne']
  have hz2 : z ^ 2 - 2 = (a + b) / (A₀ * B₀) := by
    dsimp only [z]; rw [div_pow, Real.sq_sqrt hAB.le]; field_simp
    linarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hs2 : s ^ 2 = d / (A₀ * B₀) := Real.sq_sqrt (div_nonneg hd hAB.le)
  have hden_eq : A₀ * B₀ * (z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4) =
      a + b + 12 * d + 2 * d ^ 2 / √(a * b) := by
    have hAB_sqrt : √(a * b) = A₀ * B₀ := Real.sqrt_mul ha.le b
    rw [hAB_sqrt, hz2, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; field_simp
  have hden_pos : 0 < z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4 := p4Phi_denom_pos hz s
  have hiden :
      (A₀ + B₀ + 2 * √d) ^ 2 =
        p4Phi z s * (a + b + 12 * d + 2 * d ^ 2 / √(a * b)) := by
    rw [p4Phi_apply, div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
    calc (A₀ + B₀ + 2 * √d) ^ 2 * (z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4)
        = (z + 2 * s) ^ 2 * (A₀ * B₀ * (z ^ 2 - 2 + 12 * s ^ 2 + 2 * s ^ 4)) := by
          rw [hnum_eq, mul_pow, Real.sq_sqrt hAB.le]; ring
      _ = (z + 2 * s) ^ 2 * (a + b + 12 * d + 2 * d ^ 2 / √(a * b)) := by rw [hden_eq]
  calc schattenNorm 4 (H + (W : Matrix ι ι 𝕜) * K) ^ 4
      ≤ (A₀ + B₀ + 2 * √d) ^ 2 := schattenNorm_four_add_pow_four_le hH hK W
    _ = p4Phi z s * (a + b + 12 * d + 2 * d ^ 2 / √(a * b)) := hiden
    _ ≤ p4Phi z s * RCLike.re ((H + K) * (H + K) * (H + K) * (H + K)).trace :=
        mul_le_mul_of_nonneg_left (re_trace_add_pow_four_ge_of_pos hH hK ha hb)
          (p4Phi_nonneg hz s)

end NumeratorAndDenominator

/-! ### Main Theorem, Sharpness, and Orthogonal Direct-Sum Extremals -/

section MainTheoremAndExtremals

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Theorem `thm:p4` (`\eqref{eq:p4-bound}`)** in Tang-Zhang constant form: for all
`A, B : Matrix ι ι 𝕜`, `‖A + B‖_4^4 ≤ (C^TZ_{4,2})^4 * ‖|A| + |B|‖_4^4`. -/
theorem schattenNorm_add_pow_four_le_tangZhangConst (A B : Matrix ι ι 𝕜) :
    schattenNorm 4 (A + B) ^ 4 ≤
      tangZhangConst 4 2 ^ 4 * schattenNorm 4 (CFC.abs A + CFC.abs B) ^ 4 := by
  let H := CFC.abs A
  let K := CFC.abs B
  have hH : H.PosSemidef := posSemidef_abs A
  have hK : K.PosSemidef := posSemidef_abs B
  obtain ⟨U, hA⟩ := exists_unitary_mul_abs A
  obtain ⟨V, hB⟩ := exists_unitary_mul_abs B
  let W : unitaryGroup ι 𝕜 := star U * V
  have hAB_eq : A + B = (U : Matrix ι ι 𝕜) * (H + (W : Matrix ι ι 𝕜) * K) := by
    have hUU : (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
    have hUW : (U : Matrix ι ι 𝕜) * (W : Matrix ι ι 𝕜) = (V : Matrix ι ι 𝕜) := by
      rw [show (W : Matrix ι ι 𝕜) = (U : Matrix ι ι 𝕜)ᴴ * (V : Matrix ι ι 𝕜) from rfl,
        ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    calc A + B = (U : Matrix ι ι 𝕜) * H + (V : Matrix ι ι 𝕜) * K := by rw [← hA, ← hB]
      _ = (U : Matrix ι ι 𝕜) * (H + (W : Matrix ι ι 𝕜) * K) := by
          rw [mul_add, ← Matrix.mul_assoc, hUW]
  have hnorm_lhs : schattenNorm 4 (A + B) = schattenNorm 4 (H + (W : Matrix ι ι 𝕜) * K) := by
    rw [hAB_eq, Matrix.schattenNorm_unitary_mul]
  have hnorm_rhs : schattenNorm 4 (H + K) ^ 4 =
      RCLike.re ((H + K) * (H + K) * (H + K) * (H + K)).trace :=
    schattenNorm_four_pow_four_of_posSemidef (hH.add hK)
  have hTZ1 : 1 ≤ tangZhangConst 4 2 ^ 4 :=
    one_le_pow₀ (one_lt_tangZhangConst (by norm_num) (by norm_num)).le
  have hzero {X : Matrix ι ι 𝕜} (h0 : 0 = RCLike.re (CFC.abs X * CFC.abs X * CFC.abs X *
      CFC.abs X).trace) : X = 0 := by
    rw [← schattenNorm_eq_zero_iff (by norm_num : (0 : ℝ) < 4)]
    exact eq_zero_of_pow_eq_zero <| by
      rw [← schattenNorm_abs 4 X, schattenNorm_four_pow_four_of_posSemidef (posSemidef_abs X), ← h0]
  rcases (re_trace_pow_four_nonneg hH).eq_or_lt with ha0 | ha_pos
  · rw [hzero ha0, zero_add, CFC.abs_zero, zero_add, schattenNorm_abs]
    exact le_mul_of_one_le_left (pow_nonneg (schattenNorm_nonneg 4 B) 4) hTZ1
  · rcases (re_trace_pow_four_nonneg hK).eq_or_lt with hb0 | hb_pos
    · rw [hzero hb0, add_zero, CFC.abs_zero, add_zero, schattenNorm_abs]
      exact le_mul_of_one_le_left (pow_nonneg (schattenNorm_nonneg 4 A) 4) hTZ1
    · obtain ⟨hz, hs0, hphi⟩ := schattenNorm_four_add_pow_four_le_p4Phi hH hK W ha_pos hb_pos
      have htr_nonneg : 0 ≤ RCLike.re ((H + K) * (H + K) * (H + K) * (H + K)).trace := by
        rw [← hnorm_rhs]; positivity
      rw [hnorm_lhs]
      calc schattenNorm 4 (H + (W : Matrix ι ι 𝕜) * K) ^ 4
          ≤ _ * RCLike.re ((H + K) * (H + K) * (H + K) * (H + K)).trace := hphi
        _ ≤ tangZhangConst 4 2 ^ 4 *
              RCLike.re ((H + K) * (H + K) * (H + K) * (H + K)).trace :=
            mul_le_mul_of_nonneg_right (p4Phi_le_tangZhangConst_pow_four hz hs0) htr_nonneg
        _ = tangZhangConst 4 2 ^ 4 * schattenNorm 4 (H + K) ^ 4 := by rw [hnorm_rhs]

/-- **Theorem `thm:p4` (`\eqref{eq:p4-bound}`)** in exact characteristic-root form:
`‖A + B‖_4^4 ≤ (x^2 (x + 1) / 2) * ‖|A| + |B|‖_4^4` where `x = tangZhangRoot 4 2`. -/
theorem schattenNorm_add_pow_four_le_tangZhangRoot (A B : Matrix ι ι 𝕜) :
    schattenNorm 4 (A + B) ^ 4 ≤
      (tangZhangRoot 4 2 ^ 2 * (tangZhangRoot 4 2 + 1) / 2) *
        schattenNorm 4 (CFC.abs A + CFC.abs B) ^ 4 :=
  tangZhangConst_four_two_pow_four ▸ schattenNorm_add_pow_four_le_tangZhangConst A B

/-- **Theorem `thm:p4`** in Schatten-4 norm form:
`‖A + B‖_4 ≤ C^TZ_{4,2} * ‖|A| + |B|‖_4`. -/
theorem schattenNorm_add_le_tangZhangConst (A B : Matrix ι ι 𝕜) :
    schattenNorm 4 (A + B) ≤ tangZhangConst 4 2 * schattenNorm 4 (CFC.abs A + CFC.abs B) := by
  have h4 := schattenNorm_add_pow_four_le_tangZhangConst A B
  rw [← mul_pow] at h4
  have hc : 0 ≤ tangZhangConst 4 2 := (tangZhangConst_pos (by norm_num) (by norm_num)).le
  exact (pow_le_pow_iff_left₀ (schattenNorm_nonneg 4 _)
    (mul_nonneg hc (schattenNorm_nonneg 4 _)) (by norm_num : 4 ≠ 0)).mp h4

private lemma smul_one_mul_smul_one {k : ℕ} (a b : ℝ) :
    ((a : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) * ((b : ℂ) • 1) =
      (((a * b : ℝ) : ℂ) • 1) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul]

/-- **Orthogonal direct-sum equality family** (Section 4 remark): for every block count `1 ≤ k`
and matrix size `2 * k ≤ n`, there exist rank-`k` matrices `A, B : Matrix (Fin n) (Fin n) ℂ`
with `A + B ≠ 0` attaining equality in Theorem `thm:p4`. -/
theorem exists_p4_extremal_direct_sum {k n : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ,
      A.rank = k ∧ B.rank = k ∧ A + B ≠ 0 ∧
        schattenNorm 4 (A + B) ^ 4 =
          tangZhangConst 4 2 ^ 4 * schattenNorm 4 (CFC.abs A + CFC.abs B) ^ 4 := by
  let s₀ : ℝ := p4OptInner
  have hs0_pos : 0 < s₀ := p4OptInner_pos
  have hs0_lt : s₀ < 1 / 2 := p4OptInner_lt_half
  have h1s_pos : 0 < 1 - s₀ ^ 2 := by nlinarith
  let c : ℝ := √(1 - s₀ ^ 2)
  have hc2 : s₀ * s₀ + c * c = 1 := by
    have h : c ^ 2 = 1 - s₀ ^ 2 := Real.sq_sqrt h1s_pos.le
    nlinarith
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let ι₀ : Fin k → Fin n := fun j ↦ ⟨2 * j.1, by omega⟩
  let ι₁ : Fin k → Fin n := fun j ↦ ⟨2 * j.1 + 1, by omega⟩
  have hι₀_inj : Function.Injective ι₀ := fun i j h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only [ι₀] at hv; omega)
  have hι₁_inj : Function.Injective ι₁ := fun i j h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only [ι₁] at hv; omega)
  have hι₀₁_ne (i j : Fin k) : ι₀ i ≠ ι₁ j := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [ι₀, ι₁] at hv; omega
  have horth (f : Fin k → Fin n) (hf : Function.Injective f) (i j : Fin k) :
      ⟪b (f i), b (f j)⟫_ℂ = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
    · simp [hij, b.orthonormal.2 (hf.ne hij)]
  let r₁ : Fin k → EuclideanSpace ℂ (Fin n) := fun j ↦ b (ι₀ j)
  let r₂ : Fin k → EuclideanSpace ℂ (Fin n) := fun j ↦ (s₀ : ℂ) • b (ι₀ j) + (c : ℂ) • b (ι₁ j)
  have hr₁_inner : ∀ i j, ⟪r₁ i, r₁ j⟫_ℂ = if i = j then 1 else 0 := horth ι₀ hι₀_inj
  have hr₂_inner (i j : Fin k) : ⟪r₂ i, r₂ j⟫_ℂ = if i = j then 1 else 0 := by
    have h01 (a d : Fin k) : ⟪b (ι₀ a), b (ι₁ d)⟫_ℂ = 0 := b.orthonormal.2 (hι₀₁_ne a d)
    have h10 (a d : Fin k) : ⟪b (ι₁ a), b (ι₀ d)⟫_ℂ = 0 := b.orthonormal.2 (hι₀₁_ne d a).symm
    dsimp only [r₂]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, h01, h10, horth ι₀ hι₀_inj, horth ι₁ hι₁_inj, mul_zero, add_zero,
      zero_add]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one]; exact_mod_cast hc2
    · simp [hij]
  have hr₁₂_inner (i j : Fin k) : ⟪r₁ i, r₂ j⟫_ℂ = if i = j then (s₀ : ℂ) else 0 := by
    have h01 : ⟪b (ι₀ i), b (ι₁ j)⟫_ℂ = 0 := b.orthonormal.2 (hι₀₁_ne i j)
    dsimp only [r₁, r₂]
    simp only [inner_add_right, inner_smul_right, h01, mul_zero, add_zero, horth ι₀ hι₀_inj]
    by_cases hij : i = j <;> simp [hij]
  let mkMat (u : Fin k → EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin k) ℂ :=
    Matrix.of fun i j ↦ (u j).ofLp i
  have hgram (u v : Fin k → EuclideanSpace ℂ (Fin n)) (i j : Fin k) :
      ((mkMat u)ᴴ * mkMat v) i j = ⟪u i, v j⟫_ℂ := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mkMat, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  let R₁ := mkMat r₁
  let R₂ := mkMat r₂
  have hR₁_gram : R₁ᴴ * R₁ = 1 := by ext i j; rw [hgram, hr₁_inner, Matrix.one_apply]
  have hR₂_gram : R₂ᴴ * R₂ = 1 := by ext i j; rw [hgram, hr₂_inner, Matrix.one_apply]
  have hR₁₂_gram : R₁ᴴ * R₂ = (s₀ : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext i j; rw [hgram, hr₁₂_inner, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  have hR₂₁_gram : R₂ᴴ * R₁ = (s₀ : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    calc R₂ᴴ * R₁ = (R₁ᴴ * R₂)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = (s₀ : ℂ) • 1 := by
          rw [hR₁₂_gram, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
            conjTranspose_one]
  let A : Matrix (Fin n) (Fin n) ℂ := R₁ * R₁ᴴ
  let B : Matrix (Fin n) (Fin n) ℂ := R₁ * R₂ᴴ
  have hrk (X : Matrix (Fin n) (Fin k) ℂ) (hX : Xᴴ * X = 1) : (R₁ * Xᴴ).rank = k := by
    have hle : (R₁ * Xᴴ).rank ≤ k :=
      (Matrix.rank_mul_le_left R₁ Xᴴ).trans
        ((Matrix.rank_le_card_width R₁).trans_eq (Fintype.card_fin k))
    have h1 : R₁ᴴ * (R₁ * Xᴴ) * X = 1 := by
      calc R₁ᴴ * (R₁ * Xᴴ) * X = (R₁ᴴ * R₁) * (Xᴴ * X) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR₁_gram, hX, Matrix.one_mul]
    have hge : k ≤ (R₁ * Xᴴ).rank := by
      calc k = (1 : Matrix (Fin k) (Fin k) ℂ).rank :=
          (Matrix.rank_one.trans (Fintype.card_fin k)).symm
        _ = (R₁ᴴ * (R₁ * Xᴴ) * X).rank := by rw [h1]
        _ ≤ (R₁ᴴ * (R₁ * Xᴴ)).rank := Matrix.rank_mul_le_left _ X
        _ ≤ (R₁ * Xᴴ).rank := Matrix.rank_mul_le_right R₁ᴴ _
    omega
  have habsA : CFC.abs A = R₁ * R₁ᴴ := abs_of_posSemidef (by
    simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self R₁ᴴ)
  have habsB : CFC.abs B = R₂ * R₂ᴴ := by
    let Q := R₂ * R₂ᴴ
    have hQ_psd : Q.PosSemidef := by
      simpa only [Q, conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self R₂ᴴ
    have hsq : Bᴴ * B = Q * Q := by
      calc Bᴴ * B = R₂ * (R₁ᴴ * R₁) * R₂ᴴ := by
            simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = R₂ * (R₂ᴴ * R₂) * R₂ᴴ := by rw [hR₁_gram, Matrix.mul_one, hR₂_gram, Matrix.mul_one]
        _ = Q * Q := by simp only [Q, Matrix.mul_assoc]
    rw [CFC.abs, star_eq_conjTranspose, hsq]; exact CFC.sqrt_mul_self Q hQ_psd.nonneg
  let W₁ : Matrix (Fin n) (Fin k) ℂ := R₁ + R₂
  have hAB_sum : A + B = R₁ * W₁ᴴ := by simp only [A, B, W₁, conjTranspose_add]; rw [Matrix.mul_add]
  have hW₁_gram : W₁ᴴ * W₁ = ((2 * (1 + s₀) : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    calc W₁ᴴ * W₁ = R₁ᴴ * R₁ + R₁ᴴ * R₂ + (R₂ᴴ * R₁ + R₂ᴴ * R₂) := by
          simp only [W₁, conjTranspose_add]; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      _ = 1 + (s₀ : ℂ) • 1 + ((s₀ : ℂ) • 1 + 1) := by
          rw [hR₁_gram, hR₁₂_gram, hR₂₁_gram, hR₂_gram]
      _ = ((2 * (1 + s₀) : ℝ) : ℂ) • 1 := by
          ext i j; by_cases hij : i = j <;> simp [hij]; ring
  have hnum_pow : schattenNorm 4 (A + B) ^ 4 = (k : ℝ) * (4 * (1 + s₀) ^ 2) := by
    have h4 := schattenNorm_conjTranspose_mul_self (by norm_num : (0 : ℝ) < 2) (A + B)
    rw [show (2 * 2 : ℝ) = 4 by norm_num] at h4
    have hAB_gram : (A + B)ᴴ * (A + B) = W₁ * W₁ᴴ := by
      calc (A + B)ᴴ * (A + B) = W₁ * (R₁ᴴ * R₁) * W₁ᴴ := by
            rw [hAB_sum, conjTranspose_mul, conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
        _ = W₁ * W₁ᴴ := by rw [hR₁_gram, Matrix.mul_one]
    have hherm : (W₁ᴴ * W₁)ᴴ = W₁ᴴ * W₁ := (isHermitian_conjTranspose_mul_self W₁).eq
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← h4, hAB_gram,
      schattenNorm_mul_conjTranspose_self_eq (by norm_num : (0 : ℝ) < 2) W₁,
      schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hherm, hW₁_gram,
      smul_one_mul_smul_one, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hAB_ne : A + B ≠ 0 := by
    intro h0
    rw [h0, schattenNorm_zero (by norm_num : (0 : ℝ) < 4), zero_pow (by norm_num)] at hnum_pow
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    nlinarith [sq_nonneg s₀]
  let V : Matrix (Fin n) (Fin k ⊕ Fin k) ℂ := Matrix.of fun i ↦ Sum.elim (R₁ i) (R₂ i)
  have hVVh : V * Vᴴ = CFC.abs A + CFC.abs B := by
    rw [habsA, habsB]; ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, V,
      Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  let G : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
    Matrix.fromBlocks (((1 : ℝ) : ℂ) • 1) ((s₀ : ℂ) • 1) ((s₀ : ℂ) • 1) (((1 : ℝ) : ℂ) • 1)
  have hVhV : Vᴴ * V = G := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · simpa [G, V, Matrix.mul_apply] using congrFun (congrFun hR₁_gram i) j
    · simpa [G, V, Matrix.mul_apply] using congrFun (congrFun hR₁₂_gram i) j
    · simpa [G, V, Matrix.mul_apply] using congrFun (congrFun hR₂₁_gram i) j
    · simpa [G, V, Matrix.mul_apply] using congrFun (congrFun hR₂_gram i) j
  have hblk (a₁ b₁ c₁ d₁ : ℝ) :
      ((a₁ : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) * ((b₁ : ℂ) • 1) +
        ((c₁ : ℂ) • 1) * ((d₁ : ℂ) • 1) = (((a₁ * b₁ + c₁ * d₁ : ℝ) : ℂ) • 1) := by
    rw [smul_one_mul_smul_one, smul_one_mul_smul_one, ← add_smul, ← Complex.ofReal_add]
  have hG_sq : G * G =
      Matrix.fromBlocks (((1 + s₀ ^ 2 : ℝ) : ℂ) • 1) (((2 * s₀ : ℝ) : ℂ) • 1)
        (((2 * s₀ : ℝ) : ℂ) • 1) (((1 + s₀ ^ 2 : ℝ) : ℂ) • 1) := by
    dsimp only [G]; rw [Matrix.fromBlocks_multiply, hblk, hblk, hblk, hblk]
    congr 1 <;> (congr 2; ring)
  have hG_four : G * G * G * G =
      Matrix.fromBlocks (((1 + 6 * s₀ ^ 2 + s₀ ^ 4 : ℝ) : ℂ) • 1)
        (((4 * s₀ * (1 + s₀ ^ 2) : ℝ) : ℂ) • 1)
        (((4 * s₀ * (1 + s₀ ^ 2) : ℝ) : ℂ) • 1)
        (((1 + 6 * s₀ ^ 2 + s₀ ^ 4 : ℝ) : ℂ) • 1) := by
    rw [show G * G * G * G = (G * G) * (G * G) by simp only [Matrix.mul_assoc],
      hG_sq, Matrix.fromBlocks_multiply, hblk, hblk, hblk, hblk]
    congr 1 <;> (congr 2; ring)
  have hden_pow :
      schattenNorm 4 (CFC.abs A + CFC.abs B) ^ 4 =
        (k : ℝ) * (2 * (1 + 6 * s₀ ^ 2 + s₀ ^ 4)) := by
    have hG_psd : G.PosSemidef := hVhV ▸ posSemidef_conjTranspose_mul_self V
    rw [← hVVh, schattenNorm_mul_conjTranspose_self_eq (by norm_num : (0 : ℝ) < 4) V,
      hVhV, schattenNorm_four_pow_four_of_posSemidef hG_psd, hG_four]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, map_add, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  refine ⟨A, B, hrk R₁ hR₁_gram, hrk R₂ hR₂_gram, hAB_ne, ?_⟩
  rw [hnum_pow, hden_pow, ← p4Rational_p4OptInner_eq_tangZhangConst_pow_four, p4Rational_apply]
  have hden_pos : 0 < 1 + 6 * s₀ ^ 2 + s₀ ^ 4 := p4Rational_denom_pos s₀
  dsimp only [s₀]; field_simp; ring

/-- **Sharpness and attainment for every `n ≥ 2`**: there exist `A, B : Matrix (Fin n) (Fin n) ℂ`
not both zero attaining equality in Theorem `thm:p4`. -/
theorem exists_p4_extremal {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ,
      (A ≠ 0 ∨ B ≠ 0) ∧
        schattenNorm 4 (A + B) ^ 4 =
          tangZhangConst 4 2 ^ 4 * schattenNorm 4 (CFC.abs A + CFC.abs B) ^ 4 := by
  obtain ⟨A, B, hAr, -, -, heq⟩ := exists_p4_extremal_direct_sum (k := 1) (n := n) le_rfl hn
  refine ⟨A, B, Or.inl ?_, heq⟩
  intro h0; rw [h0, Matrix.rank_zero] at hAr; omega

private lemma schattenAbsConstFixed_four_two_le {n : ℕ} (hn : 1 ≤ n) :
    schattenAbsConstFixed 4 2 n ≤ tangZhangConst 4 2 := by
  refine (schattenAbsConstFixed_le_iff (by norm_num) (by norm_num) hn).mpr fun A hA ↦ ?_
  have hpos : 0 < schattenNorm 4 (∑ k : Fin 2, CFC.abs (A k)) :=
    schattenNorm_sum_abs_pos (by norm_num) hA
  rw [div_le_iff₀ hpos, Fin.sum_univ_two, Fin.sum_univ_two]
  exact schattenNorm_add_le_tangZhangConst (A 0) (A 1)

/-- Exact fixed-dimension constant `c_4^abs(2, n) = C^TZ_{4,2}` for every `n ≥ 2`. -/
theorem schattenAbsConstFixed_four_two {n : ℕ} (hn : 2 ≤ n) :
    schattenAbsConstFixed 4 2 n = tangZhangConst 4 2 := by
  refine le_antisymm (schattenAbsConstFixed_four_two_le (by omega)) ?_
  obtain ⟨A₀, B₀, hne, heq⟩ := exists_p4_extremal hn
  let A : Fin 2 → Matrix (Fin n) (Fin n) ℂ := ![A₀, B₀]
  have hA : A ≠ 0 := by
    intro h0; rcases hne with h | h
    · exact h (by simpa [A] using congrFun h0 0)
    · exact h (by simpa [A] using congrFun h0 1)
  have hpos : 0 < schattenNorm 4 (CFC.abs A₀ + CFC.abs B₀) := by
    simpa [A, Fin.sum_univ_two] using schattenNorm_sum_abs_pos (by norm_num) hA
  have hnorm : schattenNorm 4 (A₀ + B₀) =
      tangZhangConst 4 2 * schattenNorm 4 (CFC.abs A₀ + CFC.abs B₀) :=
    (pow_left_inj₀ (schattenNorm_nonneg 4 _)
      (mul_nonneg (tangZhangConst_pos (by norm_num) (by norm_num)).le
        (schattenNorm_nonneg 4 _)) (by norm_num : 4 ≠ 0)).mp (by rwa [mul_pow])
  have hdiv :
      schattenNorm 4 (∑ k : Fin 2, A k) / schattenNorm 4 (∑ k : Fin 2, CFC.abs (A k)) =
        tangZhangConst 4 2 := by
    simp only [A, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hnorm, mul_div_cancel_right₀ _ hpos.ne']
  exact hdiv.symm.trans_le (div_le_schattenAbsConstFixed (by norm_num) hA)

/-- Exact dimension-free constant `c_4(2) = C^TZ_{4,2}` establishing the `p = 4, m = 2` case of
the Tang-Zhang conjecture. -/
theorem schattenAbsConst_four_two : schattenAbsConst 4 2 = tangZhangConst 4 2 := by
  refine le_antisymm ((schattenAbsConst_le_iff (by norm_num)).mpr fun n hn ↦
      schattenAbsConstFixed_four_two_le hn) ?_
  rw [← schattenAbsConstFixed_four_two (le_refl 2)]
  exact schattenAbsConstFixed_le_schattenAbsConst (by norm_num) (by norm_num)

end MainTheoremAndExtremals

end Papers.arxiv_2608_15558
