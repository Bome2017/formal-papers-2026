module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xing Li, Bin Zhou,
"A negative exponent range for Audenaert's complementary McCarthy trace inequality",
arXiv:2608.20937 (v1), https://arxiv.org/abs/2608.20937v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2608_20937.ParallelSumAndNegative
import Papers.arxiv_2608_20937.Preliminaries
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Equality Characterization, Coefficient Sharpness, and Scalar Normalization

This module formalizes Section 6 of Xing Li and Bin Zhou,
*A negative exponent range for Audenaert's complementary McCarthy trace inequality*
(`arXiv:2608.20937v1`):

1. **Equality characterization in the negative exponent range**
   (`complementary_mccarthy_negative_eq_iff`, `complementary_mccarthy_negative_eq_iff_scalar`,
   Proposition 6.1): for positive definite matrices `A, B` and `q < 0`,
   `Tr((A + B)^q) = Tr(A^q) + Tr(B^q) + (2^q - 2) Tr((A^(1/2) B A^(1/2))^(q/2))`
   holds if and only if `A = B`.
2. **Symmetric normalization and sharpness of `2^q - 2` on both sides**
   (`complementary_mccarthy_diag_eq`, `complementary_mccarthy_negative_coeff_sharp`,
   `complementary_mccarthy_positive_coeff_sharp`): at `A = B > 0`, both sides equal `2^q Tr(A^q)`,
   so the coefficient `2^q - 2` cannot be decreased on the negative side or increased on the
   positive side.
3. **Scalar normalization and local quadratic expansion**
   (`scalarNormalization`, `scalarNormalization_exp_eq`, `scalarNormalization_exp_isBigO`,
   `scalarNormalization_quadCoeff_neg_of_neg`, `scalarNormalization_quadCoeff_eq_zero_at_two`,
   `scalarNormalization_quadCoeff_pos_of_gt_two`,
   `scalarNormalization_quadCoeff_nonneg_of_two_le`, Equations (6.1)--(6.2)): for
   `Φ_q(a, b) = (a + b)^q - a^q - b^q - (2^q - 2)(ab)^(q/2)`,
   `Φ_q(e^t, e^(-t)) = 2^q (cosh^q t - 1) - 2 (cosh(qt) - 1) = q (2^(q - 1) - q) t^2 + O(t^4)` as
   `t → 0`.

## Main declarations

- `Papers.arxiv_2608_20937.complementary_mccarthy_negative_eq_iff`
- `Papers.arxiv_2608_20937.complementary_mccarthy_negative_eq_iff_scalar`
- `Papers.arxiv_2608_20937.complementary_mccarthy_diag_eq`
- `Papers.arxiv_2608_20937.complementary_mccarthy_negative_coeff_sharp`
- `Papers.arxiv_2608_20937.complementary_mccarthy_positive_coeff_sharp`
- `Papers.arxiv_2608_20937.scalarNormalization`
- `Papers.arxiv_2608_20937.scalarNormalization_exp_eq`
- `Papers.arxiv_2608_20937.scalarNormalization_exp_isBigO`
- `Papers.arxiv_2608_20937.scalarNormalization_quadCoeff_neg_of_neg`
- `Papers.arxiv_2608_20937.scalarNormalization_quadCoeff_eq_zero_at_two`
- `Papers.arxiv_2608_20937.scalarNormalization_quadCoeff_pos_of_gt_two`
- `Papers.arxiv_2608_20937.scalarNormalization_quadCoeff_nonneg_of_two_le`

## Source correspondence

`ak_complementary_mccarthy_arxiv.tex`:
- Proposition 6.1 (`ak_complementary_mccarthy_arxiv.tex:523-532`):
  `complementary_mccarthy_negative_eq_iff`, `complementary_mccarthy_negative_eq_iff_scalar`.
- Diagonal equality and coefficient sharpness on negative and positive sides (Section 6,
  `ak_complementary_mccarthy_arxiv.tex:568-581`): `complementary_mccarthy_diag_eq`,
  `complementary_mccarthy_negative_coeff_sharp`, `complementary_mccarthy_positive_coeff_sharp`.
- Equation (6.1) (`ak_complementary_mccarthy_arxiv.tex:590-594`): `scalarNormalization`,
  `scalarNormalization_exp_eq`.
- Equation (6.2) (`ak_complementary_mccarthy_arxiv.tex:596-600`): `scalarNormalization_exp_isBigO`,
  `scalarNormalization_quadCoeff_neg_of_neg`, `scalarNormalization_quadCoeff_eq_zero_at_two`,
  `scalarNormalization_quadCoeff_pos_of_gt_two`,
  `scalarNormalization_quadCoeff_nonneg_of_two_le`.

## Formalization notes

- `complementary_mccarthy_negative_coeff_sharp` and `complementary_mccarthy_positive_coeff_sharp`
  include `[Nonempty n]` so that the identity matrix has positive trace.
-/

public section

noncomputable section

open Asymptotics Filter Finset Set Topology
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2608_20937

/-! ### Diagonal Normalization and Equality Case for Negative Exponents -/

section EqualityNegative

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Diagonal normalization identity**: for `A > 0` and any `q : ℝ`,
`Tr((A + A)^q) = 2^q Tr(A^q)` and `Tr((A^(1/2) A A^(1/2))^(q/2)) = Tr(A^q)`. -/
theorem complementary_mccarthy_diag_eq {A : Matrix n n 𝕜} (hA : A.PosDef) (q : ℝ) :
    ((A + A) ^ q).trace = (((2 : ℝ) ^ q : ℝ) : 𝕜) * (A ^ q).trace ∧
      ((A ^ ((1 : ℝ) / 2) * A * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace = (A ^ q).trace := by
  have hAA : A + A = (2 : ℝ) • A := by rw [two_smul]
  have hleft : ((A + A) ^ q).trace = (((2 : ℝ) ^ q : ℝ) : 𝕜) * (A ^ q).trace := by
    rw [hAA, hA.smul_rpow two_pos q, Matrix.trace_smul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
  have hmid : A ^ ((1 : ℝ) / 2) * A * A ^ ((1 : ℝ) / 2) = A ^ (2 : ℝ) := by
    conv_lhs =>
      lhs
      rhs
      rw [← CFC.rpow_one A hA.posSemidef.nonneg]
    rw [← CFC.rpow_add hA.isUnit, ← CFC.rpow_add hA.isUnit]
    congr 1
    ring
  have hright : ((A ^ ((1 : ℝ) / 2) * A * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace =
      (A ^ q).trace := by
    rw [hmid, CFC.rpow_rpow A 2 (q / 2) hA.isStrictlyPositive, show (2 : ℝ) * (q / 2) = q by ring]
  exact ⟨hleft, hright⟩

private lemma posDef_rpow_inv_eq {X : Matrix n n 𝕜} (hX : X.PosDef) (s : ℝ) :
    (X ^ s)⁻¹ = X ^ (-s) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← CFC.rpow_add hX.isUnit, add_neg_cancel, CFC.rpow_zero X hX.posSemidef.nonneg]

private lemma posDef_inv_eq_rpow_neg_one {X : Matrix n n 𝕜} (hX : X.PosDef) :
    X⁻¹ = X ^ (-1 : ℝ) := by
  rw [← posDef_rpow_inv_eq hX 1, CFC.rpow_one X hX.posSemidef.nonneg]

private lemma parallelSum_eq_rpow_half_of_posDef {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) :
    let Z := X ^ (-(1 : ℝ) / 2) * Y * X ^ (-(1 : ℝ) / 2)
    Matrix.parallelSum X Y = X ^ ((1 : ℝ) / 2) * (1 + Z⁻¹)⁻¹ * X ^ ((1 : ℝ) / 2) := by
  intro Z
  have hXm12 := hX.rpow_posDef (-(1 : ℝ) / 2)
  have hZ : Z.PosDef := by
    have heq : Z = (X ^ (-(1 : ℝ) / 2))ᴴ * Y * X ^ (-(1 : ℝ) / 2) := by
      rw [hXm12.isHermitian.eq]
    rw [heq]
    exact hY.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hXm12.isUnit)
  have hZinv : Z⁻¹ = X ^ ((1 : ℝ) / 2) * Y⁻¹ * X ^ ((1 : ℝ) / 2) := by
    have hinv_neg : (X ^ (-(1 : ℝ) / 2))⁻¹ = X ^ ((1 : ℝ) / 2) := by
      rw [posDef_rpow_inv_eq hX (-(1 : ℝ) / 2), neg_div, neg_neg]
    simp only [Z, Matrix.mul_inv_rev, hinv_neg, Matrix.mul_assoc]
  have h1Z : 1 + Z⁻¹ = X ^ ((1 : ℝ) / 2) * (X⁻¹ + Y⁻¹) * X ^ ((1 : ℝ) / 2) := by
    have hX12_sq : X ^ ((1 : ℝ) / 2) * X⁻¹ * X ^ ((1 : ℝ) / 2) = 1 := by
      rw [posDef_inv_eq_rpow_neg_one hX, ← CFC.rpow_add hX.isUnit, ← CFC.rpow_add hX.isUnit,
        show (1 : ℝ) / 2 + -1 + (1 : ℝ) / 2 = 0 by ring, CFC.rpow_zero X hX.posSemidef.nonneg]
    rw [hZinv, Matrix.mul_add, Matrix.add_mul, hX12_sq]
  have h1Z_inv : (1 + Z⁻¹)⁻¹ = X ^ (-(1 : ℝ) / 2) * (X⁻¹ + Y⁻¹)⁻¹ * X ^ (-(1 : ℝ) / 2) := by
    have hinv_pos : (X ^ ((1 : ℝ) / 2))⁻¹ = X ^ (-(1 : ℝ) / 2) := by
      rw [posDef_rpow_inv_eq hX ((1 : ℝ) / 2), neg_div]
    rw [h1Z, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_pos, Matrix.mul_assoc]
  have hcancel : ∀ M : Matrix n n 𝕜,
      X ^ ((1 : ℝ) / 2) * (X ^ (-(1 : ℝ) / 2) * M * X ^ (-(1 : ℝ) / 2)) * X ^ ((1 : ℝ) / 2) =
        M := fun M ↦ by
    have h1 : X ^ ((1 : ℝ) / 2) * X ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← CFC.rpow_add hX.isUnit, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
        CFC.rpow_zero X hX.posSemidef.nonneg]
    have h2 : X ^ (-(1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = 1 := by
      rw [← CFC.rpow_add hX.isUnit, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring,
        CFC.rpow_zero X hX.posSemidef.nonneg]
    calc
      _ = (X ^ ((1 : ℝ) / 2) * X ^ (-(1 : ℝ) / 2)) * M *
            (X ^ (-(1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2)) := by
        simp only [Matrix.mul_assoc]
      _ = M := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  rw [hX.parallelSum_eq_inv_add_inv hY, h1Z_inv, hcancel]

private lemma eq_of_parallelSum_eq_half_geometricMean {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef)
    (heq : Matrix.parallelSum X Y = ((1 : ℝ) / 2) • TauCeti.geometricMean X Y) : X = Y := by
  set Z : Matrix n n 𝕜 := X ^ (-(1 : ℝ) / 2) * Y * X ^ (-(1 : ℝ) / 2)
  have hXm12 := hX.rpow_posDef (-(1 : ℝ) / 2)
  have hZ : Z.PosDef := by
    have h : Z = (X ^ (-(1 : ℝ) / 2))ᴴ * Y * X ^ (-(1 : ℝ) / 2) := by
      rw [hXm12.isHermitian.eq]
    rw [h]
    exact hY.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hXm12.isUnit)
  have hpar := parallelSum_eq_rpow_half_of_posDef hX hY
  dsimp only at hpar
  have hgm :
      TauCeti.geometricMean X Y = X ^ ((1 : ℝ) / 2) * Z ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := by
    rw [← hX.weightedGeometricMean_half Y, Matrix.weightedGeometricMean_def]
  rw [hpar, hgm] at heq
  have hconj := congrArg (fun M ↦ X ^ (-(1 : ℝ) / 2) * M * X ^ (-(1 : ℝ) / 2)) heq
  have hcancel : ∀ M : Matrix n n 𝕜,
      X ^ (-(1 : ℝ) / 2) * (X ^ ((1 : ℝ) / 2) * M * X ^ ((1 : ℝ) / 2)) * X ^ (-(1 : ℝ) / 2) =
        M := fun M ↦ by
    have h1 : X ^ (-(1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = 1 := by
      rw [← CFC.rpow_add hX.isUnit, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring,
        CFC.rpow_zero X hX.posSemidef.nonneg]
    have h2 : X ^ ((1 : ℝ) / 2) * X ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← CFC.rpow_add hX.isUnit, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
        CFC.rpow_zero X hX.posSemidef.nonneg]
    calc
      _ = (X ^ (-(1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2)) * M *
            (X ^ ((1 : ℝ) / 2) * X ^ (-(1 : ℝ) / 2)) := by
        simp only [Matrix.mul_assoc]
      _ = M := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hcancel] at hconj
  have h1Z_pd : (1 + Z⁻¹).PosDef := Matrix.PosDef.one.add hZ.inv
  have hmul1 : (1 + Z⁻¹) * (1 + Z⁻¹)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1Z_pd.isUnit)
  have hmul2 := congrArg (fun M ↦ (1 + Z⁻¹) * M) hconj
  rw [hmul1, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul] at hmul2
  have hZinv_mul : Z⁻¹ * Z ^ ((1 : ℝ) / 2) = Z ^ (-(1 : ℝ) / 2) := by
    rw [posDef_inv_eq_rpow_neg_one hZ, ← CFC.rpow_add hZ.isUnit]
    congr 1
    ring
  rw [hZinv_mul] at hmul2
  have hmul3 := congrArg (fun M ↦ Z ^ ((1 : ℝ) / 2) * M) hmul2
  rw [Matrix.mul_one, Matrix.mul_smul, Matrix.mul_add, ← CFC.rpow_add hZ.isUnit,
    ← CFC.rpow_add hZ.isUnit, add_halves, CFC.rpow_one Z hZ.posSemidef.nonneg,
    show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, CFC.rpow_zero Z hZ.posSemidef.nonneg] at hmul3
  have htwo := congrArg (fun M : Matrix n n 𝕜 ↦ (2 : ℝ) • M) hmul3
  rw [smul_smul, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, one_smul] at htwo
  set W : Matrix n n 𝕜 := Z ^ ((1 : ℝ) / 2) - 1
  have hW_herm : W.IsHermitian :=
    (hZ.rpow_posDef ((1 : ℝ) / 2)).isHermitian.sub Matrix.isHermitian_one
  have hW_sq : Wᴴ * W = 0 := by
    rw [hW_herm.eq]
    simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      ← CFC.rpow_add hZ.isUnit, add_halves, CFC.rpow_one Z hZ.posSemidef.nonneg]
    rw [two_smul] at htwo
    calc
      Z - Z ^ ((1 : ℝ) / 2) - (Z ^ ((1 : ℝ) / 2) - 1)
        = (Z + 1) - (Z ^ ((1 : ℝ) / 2) + Z ^ ((1 : ℝ) / 2)) := by abel
      _ = 0 := by rw [htwo, sub_self]
  have hW_zero : W = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hW_sq
  have hZ12_one : Z ^ ((1 : ℝ) / 2) = 1 := sub_eq_zero.mp hW_zero
  have hZ_one : Z = 1 := by
    rw [← CFC.rpow_one Z hZ.posSemidef.nonneg, ← add_halves (1 : ℝ),
      CFC.rpow_add hZ.isUnit, hZ12_one, Matrix.mul_one]
  have hY_eq := congrArg (fun M ↦ X ^ ((1 : ℝ) / 2) * M * X ^ ((1 : ℝ) / 2)) hZ_one
  dsimp only [Z] at hY_eq
  have hcancel_left : X ^ ((1 : ℝ) / 2) *
      (X ^ (-(1 : ℝ) / 2) * Y * X ^ (-(1 : ℝ) / 2)) * X ^ ((1 : ℝ) / 2) = Y := by
    have h1 : X ^ ((1 : ℝ) / 2) * X ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← CFC.rpow_add hX.isUnit, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
        CFC.rpow_zero X hX.posSemidef.nonneg]
    have h2 : X ^ (-(1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = 1 := by
      rw [← CFC.rpow_add hX.isUnit, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring,
        CFC.rpow_zero X hX.posSemidef.nonneg]
    calc
      _ = (X ^ ((1 : ℝ) / 2) * X ^ (-(1 : ℝ) / 2)) * Y *
            (X ^ (-(1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2)) := by
        simp only [Matrix.mul_assoc]
      _ = Y := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hcancel_right : X ^ ((1 : ℝ) / 2) * (1 : Matrix n n 𝕜) * X ^ ((1 : ℝ) / 2) = X := by
    rw [Matrix.mul_one, ← CFC.rpow_add hX.isUnit, add_halves, CFC.rpow_one X hX.posSemidef.nonneg]
  rw [hcancel_left, hcancel_right] at hY_eq
  exact hY_eq.symm

/-- **Equality characterization in the negative exponent range**: for positive definite matrices
`A, B` and `q < 0`,
`re Tr((A + B)^q) = re Tr(A^q) + re Tr(B^q) + (2^q - 2) re Tr((A^(1/2) B A^(1/2))^(q/2))`
if and only if `A = B`. -/
theorem complementary_mccarthy_negative_eq_iff {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {q : ℝ} (hq : q < 0) :
    RCLike.re ((A + B) ^ q).trace =
        RCLike.re (A ^ q).trace + RCLike.re (B ^ q).trace +
          ((2 : ℝ) ^ q - 2) *
            RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace ↔
      A = B := by
  constructor
  · intro heq
    set r : ℝ := -q
    have hr : 0 < r := neg_pos.mpr hq
    have hq_eq : q = -r := (neg_neg q).symm
    set X : Matrix n n 𝕜 := A⁻¹
    set Y : Matrix n n 𝕜 := B⁻¹
    have hX : X.PosDef := hA.inv
    have hY : Y.PosDef := hB.inv
    have hAB : (A + B) ^ q = (Matrix.parallelSum X Y) ^ r := by
      rw [hq_eq, (hA.add hB).rpow_neg r, hX.parallelSum_eq_inv_add_inv hY]
      simp only [X, Y,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)]
    have hAq : A ^ q = X ^ r := by rw [hq_eq, hA.rpow_neg r]
    have hBq : B ^ q = Y ^ r := by rw [hq_eq, hB.rpow_neg r]
    have hmid_pd : (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)).PosDef := by
      have hA12 := hA.rpow_posDef ((1 : ℝ) / 2)
      have h : A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2) =
          (A ^ ((1 : ℝ) / 2))ᴴ * B * A ^ ((1 : ℝ) / 2) := by
        rw [hA12.isHermitian.eq]
      rw [h]
      exact hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hA12.isUnit)
    have hmix_inv : (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2))⁻¹ =
        X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2) := by
      have hinv_half : (A ^ ((1 : ℝ) / 2))⁻¹ = X ^ ((1 : ℝ) / 2) := by
        rw [← hA.rpow_neg ((1 : ℝ) / 2), Matrix.nonsing_inv_eq_ringInverse,
          CFC.inverse_rpow A ((1 : ℝ) / 2) hA.isStrictlyPositive]
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_half, Matrix.mul_assoc]
    have hmix : RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace =
        Matrix.schattenNorm r (X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) ^ r := by
      rw [show q / 2 = -(r / 2) by simp only [r]; ring, hmid_pd.rpow_neg (r / 2), hmix_inv]
      set M : Matrix n n 𝕜 := X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)
      have hX12 := hX.rpow_posDef ((1 : ℝ) / 2)
      have hY12 := hY.rpow_posDef ((1 : ℝ) / 2)
      have hM_unit : IsUnit M := hX12.isUnit.mul hY12.isUnit
      have hAbs_unit : IsUnit (CFC.abs M) :=
        isUnit_of_mul_isUnit_left (by rw [Matrix.abs_mul_self]; exact hM_unit.star.mul hM_unit)
      have hAbs_pd : (CFC.abs M).PosDef :=
        (Matrix.posSemidef_abs M).posDef_iff_isUnit.mpr hAbs_unit
      have hMMH : M * Mᴴ = X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2) := by
        simp only [M, Matrix.conjTranspose_mul, hX12.isHermitian.eq, hY12.isHermitian.eq,
          Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc (Y ^ ((1 : ℝ) / 2)), ← CFC.rpow_add hY.isUnit, add_halves,
          CFC.rpow_one Y hY.posSemidef.nonneg]
      have hMHM_eq : Mᴴ * M = (CFC.abs M) ^ (2 : ℝ) := by
        rw [← Matrix.abs_mul_self, show (2 : ℝ) = 1 + 1 by norm_num, CFC.rpow_add hAbs_unit,
          CFC.rpow_one (CFC.abs M) (Matrix.posSemidef_abs M).nonneg]
      have htr_eq : RCLike.re ((Mᴴ * M) ^ (r / 2)).trace =
          RCLike.re ((M * Mᴴ) ^ (r / 2)).trace :=
        le_antisymm
          ((Matrix.isLogMajorizedBy_conjTranspose_mul_self M).re_trace_rpow_le (half_pos hr).le)
          (((Matrix.posSemidef_conjTranspose_mul_self M).isLogMajorizedBy_of_charpoly_eq
            (Matrix.isHermitian_mul_conjTranspose_self M)
            (Matrix.charpoly_mul_comm M Mᴴ)).re_trace_rpow_le (half_pos hr).le)
      have habs_nonneg : 0 ≤ RCLike.re (((CFC.abs M) ^ r).trace) := by
        simpa only [map_zero] using
          (RCLike.le_iff_re_im.mp (Matrix.posSemidef_rpow (CFC.abs M) r).trace_nonneg).1
      have habs_rpow : ((CFC.abs M) ^ (2 : ℝ)) ^ (r / 2) = (CFC.abs M) ^ r := by
        rw [CFC.rpow_rpow (CFC.abs M) 2 (r / 2) hAbs_pd.isStrictlyPositive,
          show (2 : ℝ) * (r / 2) = r by ring]
      rw [← hMMH, ← htr_eq, hMHM_eq, habs_rpow, Matrix.schattenNorm_eq_re_trace_rpow,
        ← Real.rpow_mul habs_nonneg, one_div_mul_cancel hr.ne', Real.rpow_one]
    rw [hAB, hAq, hBq, hmix, show q = -r by simp only [r]; ring] at heq
    set H : Matrix n n 𝕜 := Matrix.parallelSum X Y
    set G : ℝ := Matrix.schattenNorm r (X ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2)) ^ r
    set S : ℝ := RCLike.re (X ^ r).trace + RCLike.re (Y ^ r).trace
    have hH_le_D : H ≤ ((1 : ℝ) / 2) • TauCeti.geometricMean X Y := by
      have hchain := (symmetricMeanChain hX hY).1
      rw [harmonicMean_def] at hchain
      have hsmul := smul_le_smul_of_nonneg_left hchain (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [smul_smul, show ((1 : ℝ) / 2) * (2 : ℝ) = 1 by norm_num, one_smul] at hsmul
    have hgm_pd : (TauCeti.geometricMean X Y).PosDef := by
      rw [← hX.weightedGeometricMean_half Y]
      exact hX.weightedGeometricMean_posDef hY ((1 : ℝ) / 2)
    have hD_tr : RCLike.re ((((1 : ℝ) / 2) • TauCeti.geometricMean X Y) ^ r).trace =
        (2 : ℝ) ^ (-r) * RCLike.re ((TauCeti.geometricMean X Y) ^ r).trace := by
      have hhalf_rpow : ((1 : ℝ) / 2) ^ r = (2 : ℝ) ^ (-r) := by
        rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
      rw [hgm_pd.smul_rpow (by norm_num : (0 : ℝ) < 1 / 2), Matrix.trace_smul,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, RCLike.re_ofReal_mul, hhalf_rpow]
    have h1 : RCLike.re (H ^ r).trace ≤
        RCLike.re ((((1 : ℝ) / 2) • TauCeti.geometricMean X Y) ^ r).trace :=
      re_trace_rpow_le_of_le (hX.posDef_parallelSum hY).posSemidef hH_le_D hr
    have h2 : RCLike.re ((TauCeti.geometricMean X Y) ^ r).trace ≤ G :=
      trace_geometricMean_rpow_le hX hY hr
    have h3 : 2 * G ≤ S := by
      have hh := schattenNorm_sqrt_mul_sqrt_le hX hY hr
      linarith [hh.1, hh.2]
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (-r) := Real.rpow_pos_of_pos two_pos (-r)
    have h1' : RCLike.re (H ^ r).trace ≤ (2 : ℝ) ^ (-r) * G := by
      rw [hD_tr] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 h2r_pos.le)
    have hgm_eq : RCLike.re ((TauCeti.geometricMean X Y) ^ r).trace = G := by
      nlinarith
    have hD_eq : RCLike.re (H ^ r).trace =
        RCLike.re ((((1 : ℝ) / 2) • TauCeti.geometricMean X Y) ^ r).trace := by
      rw [hD_tr, hgm_eq]
      nlinarith
    have hH_eq_D : H = ((1 : ℝ) / 2) • TauCeti.geometricMean X Y :=
      eq_of_le_of_re_trace_rpow_eq (hX.posDef_parallelSum hY).posSemidef hH_le_D hr hD_eq
    have hXY : X = Y := eq_of_parallelSum_eq_half_geometricMean hX hY hH_eq_D
    have hinv_eq := congrArg (fun M : Matrix n n 𝕜 ↦ M⁻¹) hXY
    simpa only [X, Y,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)] using
      hinv_eq
  · rintro rfl
    obtain ⟨h1, h2⟩ := complementary_mccarthy_diag_eq hA q
    rw [h1, h2, RCLike.re_ofReal_mul]
    ring

/-- Scalar-order variant of `complementary_mccarthy_negative_eq_iff` in `𝕜`. -/
theorem complementary_mccarthy_negative_eq_iff_scalar {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) {q : ℝ} (hq : q < 0) :
    ((A + B) ^ q).trace =
        (A ^ q).trace + (B ^ q).trace +
          (((2 : ℝ) ^ q - 2 : ℝ) : 𝕜) *
            ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace ↔
      A = B := by
  constructor
  · intro heq
    exact (complementary_mccarthy_negative_eq_iff hA hB hq).mp (by
      simpa only [map_add, RCLike.re_ofReal_mul] using congrArg RCLike.re heq)
  · rintro rfl
    obtain ⟨h1, h2⟩ := complementary_mccarthy_diag_eq hA q
    rw [h1, h2]
    push_cast
    ring

/-- **Sharpness of the negative-side coefficient `2^q - 2`**: on any
nonempty index type `n`, for every `q : ℝ` and every `c < 2^q - 2`, there exist positive definite
matrices `A, B` (specifically `A = B = 1`) for which the upper bound with `c` fails. -/
theorem complementary_mccarthy_negative_coeff_sharp [Nonempty n] {q c : ℝ}
    (hc : c < (2 : ℝ) ^ q - 2) :
    ∃ A B : Matrix n n 𝕜, A.PosDef ∧ B.PosDef ∧
      RCLike.re (A ^ q).trace + RCLike.re (B ^ q).trace +
          c * RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace <
        RCLike.re ((A + B) ^ q).trace := by
  refine ⟨1, 1, Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  obtain ⟨h1, h2⟩ := complementary_mccarthy_diag_eq (Matrix.PosDef.one (n := n) (R := 𝕜)) q
  have h1_rpow : ((1 : Matrix n n 𝕜) ^ q) = 1 := CFC.one_rpow
  have h1_tr : RCLike.re ((1 : Matrix n n 𝕜).trace) = (Fintype.card n : ℝ) := by
    simp [Matrix.trace]
  rw [congrArg RCLike.re h1, congrArg RCLike.re h2, RCLike.re_ofReal_mul, h1_rpow, h1_tr]
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- **Sharpness of the positive-side coefficient `2^q - 2`**: on any
nonempty index type `n`, for every `q : ℝ` and every `c > 2^q - 2`, there exist positive
semidefinite (in fact positive definite) matrices `A, B` (specifically `A = B = 1`) for which the
reverse inequality with `c` fails. -/
theorem complementary_mccarthy_positive_coeff_sharp [Nonempty n] {q c : ℝ}
    (hc : (2 : ℝ) ^ q - 2 < c) :
    ∃ A B : Matrix n n 𝕜, A.PosDef ∧ B.PosDef ∧
      RCLike.re ((A + B) ^ q).trace <
        RCLike.re (A ^ q).trace + RCLike.re (B ^ q).trace +
          c * RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ (q / 2)).trace := by
  refine ⟨1, 1, Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  obtain ⟨h1, h2⟩ := complementary_mccarthy_diag_eq (Matrix.PosDef.one (n := n) (R := 𝕜)) q
  have h1_rpow : ((1 : Matrix n n 𝕜) ^ q) = 1 := CFC.one_rpow
  have h1_tr : RCLike.re ((1 : Matrix n n 𝕜).trace) = (Fintype.card n : ℝ) := by
    simp [Matrix.trace]
  rw [congrArg RCLike.re h1, congrArg RCLike.re h2, RCLike.re_ofReal_mul, h1_rpow, h1_tr]
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

end EqualityNegative

/-! ### Scalar Normalization and Local Expansion -/

section ScalarNormalization

/-- The scalar normalization function
`Φ_q(a, b) = (a + b)^q - a^q - b^q - (2^q - 2) (a b)^(q/2)`. -/
public abbrev scalarNormalization (q a b : ℝ) : ℝ :=
  (a + b) ^ q - a ^ q - b ^ q - ((2 : ℝ) ^ q - 2) * (a * b) ^ (q / 2)

/-- Definitional unfolding of `scalarNormalization`. -/
lemma scalarNormalization_def (q a b : ℝ) :
    scalarNormalization q a b =
      (a + b) ^ q - a ^ q - b ^ q - ((2 : ℝ) ^ q - 2) * (a * b) ^ (q / 2) := rfl

/-- Homogeneity of `scalarNormalization` of degree `q`: for `s > 0`
and `a, b ≥ 0`, `Φ_q(s a, s b) = s^q Φ_q(a, b)`. -/
theorem scalarNormalization_homog (q : ℝ) {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scalarNormalization q (s * a) (s * b) = s ^ q * scalarNormalization q a b := by
  have hsum : (s * a + s * b) ^ q = s ^ q * (a + b) ^ q := by
    rw [← mul_add, Real.mul_rpow hs.le (add_nonneg ha hb)]
  have hprod : (s * a * (s * b)) ^ (q / 2) = s ^ q * (a * b) ^ (q / 2) := by
    rw [show s * a * (s * b) = s ^ (2 : ℝ) * (a * b) by rw [Real.rpow_two]; ring,
      Real.mul_rpow (Real.rpow_nonneg hs.le 2) (mul_nonneg ha hb),
      ← Real.rpow_mul hs.le, show (2 : ℝ) * (q / 2) = q by ring]
  rw [scalarNormalization_def, scalarNormalization_def, hsum,
    Real.mul_rpow hs.le ha, Real.mul_rpow hs.le hb, hprod]
  ring

/-- **Exact hyperbolic identity for the scalar normalization** (Equation (6.1),
`ak_complementary_mccarthy_arxiv.tex:590-594`):
for all `q, t : ℝ`, `Φ_q(e^t, e^(-t)) = 2^q (cosh^q t - 1) - 2 (cosh(q t) - 1)`. -/
theorem scalarNormalization_exp_eq (q t : ℝ) :
    scalarNormalization q (Real.exp t) (Real.exp (-t)) =
      (2 : ℝ) ^ q * (Real.cosh t ^ q - 1) - 2 * (Real.cosh (q * t) - 1) := by
  have hsum : Real.exp t + Real.exp (-t) = 2 * Real.cosh t := by
    rw [Real.cosh_eq]
    ring
  have hpow : (Real.exp t + Real.exp (-t)) ^ q = (2 : ℝ) ^ q * Real.cosh t ^ q := by
    rw [hsum, Real.mul_rpow (by norm_num) (Real.cosh_pos t).le]
  have hqsum : Real.exp t ^ q + Real.exp (-t) ^ q = 2 * Real.cosh (q * t) := by
    rw [← Real.exp_mul, ← Real.exp_mul, Real.cosh_eq]
    ring_nf
  have hprod : (Real.exp t * Real.exp (-t)) ^ (q / 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, Real.one_rpow]
  rw [scalarNormalization_def, hpow, hprod]
  linarith

private lemma hasDerivAt_cosh_real (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  have heq : Real.cosh = fun s : ℝ ↦ (Real.exp s + Real.exp (-s)) / 2 := funext Real.cosh_eq
  rw [heq]
  have h1 := Real.hasDerivAt_exp t
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  convert (h1.add h2).div_const (2 : ℝ) using 1
  rw [Real.sinh_eq]
  ring

private lemma hasDerivAt_sinh_real (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have heq : Real.sinh = fun s : ℝ ↦ (Real.exp s - Real.exp (-s)) / 2 := funext Real.sinh_eq
  rw [heq]
  have h1 := Real.hasDerivAt_exp t
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  convert (h1.sub h2).div_const (2 : ℝ) using 1
  rw [Real.cosh_eq]
  ring

private lemma contDiff_cosh_real : ContDiff ℝ (⊤ : ℕ∞) Real.cosh := by
  have heq : Real.cosh = fun s : ℝ ↦ (Real.exp s + Real.exp (-s)) / 2 := funext Real.cosh_eq
  rw [heq]
  exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma iteratedDeriv_even_at_zero {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t) {k : ℕ}
    (hk : Odd k) : iteratedDeriv k f 0 = 0 := by
  have hcomp : ∀ t, iteratedDeriv k (fun s ↦ f (-s)) t = (-1 : ℝ) ^ k * iteratedDeriv k f (-t) :=
    fun t ↦ by
      simpa only [smul_eq_mul, neg_one_mul] using iteratedDeriv_comp_neg k f t
  have h0 := hcomp 0
  have hfun : (fun s ↦ f (-s)) = f := funext heven
  rw [hfun, neg_zero, hk.neg_one_pow] at h0
  linarith

private lemma deriv_cosh_rpow (q t : ℝ) :
    deriv (fun s : ℝ ↦ Real.cosh s ^ q) t = q * Real.cosh t ^ (q - 1) * Real.sinh t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cosh s ^ q)
      (Real.sinh t * q * Real.cosh t ^ (q - 1)) t :=
    (hasDerivAt_cosh_real t).rpow_const (Or.inl (Real.cosh_pos t).ne')
  rw [h2.deriv]
  ring

private lemma deriv_cosh_mul (q t : ℝ) :
    deriv (fun s : ℝ ↦ Real.cosh (q * s)) t = q * Real.sinh (q * t) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ q * s) q t := by
    simpa using (hasDerivAt_id t).const_mul q
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cosh (q * s)) (Real.sinh (q * t) * q) t :=
    (hasDerivAt_cosh_real (q * t)).comp t h1
  rw [h2.deriv, mul_comm]

private lemma iteratedDeriv_two_cosh_rpow_zero (q : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.cosh s ^ q) 0 = q := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun s : ℝ ↦ Real.cosh s ^ q) =
      fun s : ℝ ↦ (q * Real.cosh s ^ (q - 1)) * Real.sinh s := funext (deriv_cosh_rpow q)
  rw [hfn]
  have h1 : HasDerivAt (fun s : ℝ ↦ q * Real.cosh s ^ (q - 1))
      (q * (Real.sinh 0 * (q - 1) * Real.cosh 0 ^ (q - 1 - 1))) 0 :=
    ((hasDerivAt_cosh_real 0).rpow_const (Or.inl (Real.cosh_pos 0).ne')).const_mul q
  have hprod : HasDerivAt (fun s : ℝ ↦ (q * Real.cosh s ^ (q - 1)) * Real.sinh s)
      ((q * (Real.sinh 0 * (q - 1) * Real.cosh 0 ^ (q - 1 - 1))) * Real.sinh 0 +
        (q * Real.cosh 0 ^ (q - 1)) * Real.cosh 0) 0 :=
    h1.mul (hasDerivAt_sinh_real 0)
  rw [hprod.deriv]
  simp

private lemma iteratedDeriv_two_cosh_mul_zero (q : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.cosh (q * s)) 0 = q ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun s : ℝ ↦ Real.cosh (q * s)) = fun s : ℝ ↦ q * Real.sinh (q * s) :=
    funext (deriv_cosh_mul q)
  rw [hfn]
  have h1 : HasDerivAt (fun s : ℝ ↦ q * s) q 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul q
  have h2 : HasDerivAt (fun s : ℝ ↦ q * Real.sinh (q * s)) (q * (Real.cosh (q * 0) * q)) 0 :=
    ((hasDerivAt_sinh_real (q * 0)).comp 0 h1).const_mul q
  rw [h2.deriv]
  simp [sq]

/-- **Local fourth-order Taylor expansion of the scalar normalization** (Equation (6.2),
`ak_complementary_mccarthy_arxiv.tex:596-600`): for every `q : ℝ`,
`Φ_q(e^t, e^(-t)) - q (2^(q - 1) - q) t^2 = O(t^4)` as `t → 0`. -/
theorem scalarNormalization_exp_isBigO (q : ℝ) :
    (fun t : ℝ ↦ scalarNormalization q (Real.exp t) (Real.exp (-t)) -
        q * ((2 : ℝ) ^ (q - 1) - q) * t ^ 2) =O[𝓝 0] fun t : ℝ ↦ t ^ 4 := by
  let f : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ q * (Real.cosh t ^ q - 1) - 2 * (Real.cosh (q * t) - 1)
  have hf_eq : ∀ t : ℝ, scalarNormalization q (Real.exp t) (Real.exp (-t)) = f t :=
    scalarNormalization_exp_eq q
  have hcosh_rpow_eq : (fun t : ℝ ↦ Real.cosh t ^ q) =
      fun t : ℝ ↦ Real.exp (q * Real.log (Real.cosh t)) := by
    ext t
    rw [Real.rpow_def_of_pos (Real.cosh_pos t), mul_comm]
  have hcosh_rpow : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.cosh t ^ q) := by
    rw [hcosh_rpow_eq]
    exact Real.contDiff_exp.comp
      (contDiff_const.mul (ContDiff.log contDiff_cosh_real fun t ↦ (Real.cosh_pos t).ne'))
  have hcosh_mul : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.cosh (q * t)) :=
    contDiff_cosh_real.comp (contDiff_const.mul contDiff_id)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_const.mul (hcosh_rpow.sub contDiff_const)).sub
      (contDiff_const.mul (hcosh_mul.sub contDiff_const))
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
    simp only [f, Real.cosh_neg, mul_neg]
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : deriv f 0 = 0 := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_even_at_zero hf_even odd_one
  have hf2 : iteratedDeriv 2 f 0 = 2 * q * ((2 : ℝ) ^ (q - 1) - q) := by
    let g1 : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ q * Real.cosh t ^ q
    let g2 : ℝ → ℝ := fun t ↦ 2 * Real.cosh (q * t)
    have hdecomp : f = (g1 - g2) + fun _ : ℝ ↦ 2 - (2 : ℝ) ^ q := by
      ext t
      simp only [f, g1, g2, Pi.add_apply, Pi.sub_apply]
      ring
    have hg1 : ContDiff ℝ (⊤ : ℕ∞) g1 := contDiff_const.mul hcosh_rpow
    have hg2 : ContDiff ℝ (⊤ : ℕ∞) g2 := contDiff_const.mul hcosh_mul
    have h2_le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    have hg12 : ContDiffAt ℝ (2 : ℕ∞) (g1 - g2) 0 :=
      (hg1.sub hg2).contDiffAt.of_le h2_le_top
    have hc_const : ContDiffAt ℝ (2 : ℕ∞) (fun _ : ℝ ↦ 2 - (2 : ℝ) ^ q) 0 :=
      contDiff_const.contDiffAt.of_le h2_le_top
    have hg1_2 : ContDiffAt ℝ (2 : ℕ∞) g1 0 := hg1.contDiffAt.of_le h2_le_top
    have hg2_2 : ContDiffAt ℝ (2 : ℕ∞) g2 0 := hg2.contDiffAt.of_le h2_le_top
    rw [hdecomp, iteratedDeriv_add hg12 hc_const, iteratedDeriv_sub hg1_2 hg2_2]
    simp only [g1, g2, iteratedDeriv_const_mul_field, iteratedDeriv_two_cosh_rpow_zero,
      iteratedDeriv_two_cosh_mul_zero, iteratedDeriv_const,
      OfNat.ofNat_ne_zero, ↓reduceIte, add_zero]
    have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
    rw [h2q]
    ring
  have hf3 : iteratedDeriv 3 f 0 = 0 :=
    iteratedDeriv_even_at_zero hf_even (by decide : Odd 3)
  have hcont4 : Continuous (iteratedDeriv 4 f) :=
    hf_smooth.continuous_iteratedDeriv 4 (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont4.continuousOn (s := Icc (-1 : ℝ) 1))
  rw [Asymptotics.isBigO_iff]
  refine ⟨max M 0 / 24, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have ht_mem : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ht.le
  have hsub_uIcc : uIcc (0 : ℝ) t ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht_mem
  have h4_le_top : ((4 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := 3) (M := max M 0) (x₀ := 0)
    (x := t) (fun z _ ↦ hf_smooth.contDiffAt.of_le h4_le_top)
    (fun z hz ↦ (hM z (hsub_uIcc (Ioo_subset_Icc_self hz))).trans (le_max_left M 0))
  have htaylor : taylorWithinEval f 3 Set.univ 0 t = q * ((2 : ℝ) ^ (q - 1) - q) * t ^ 2 := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, sub_zero]
    norm_num
    rw [hf0, hf1, hf2, hf3]
    ring
  simp_rw [hf_eq]
  rw [htaylor, sub_zero] at hrem
  have hnorm_t4 : ‖t ^ 4‖ = |t| ^ 4 := by
    rw [Real.norm_eq_abs, abs_pow]
  rw [Real.norm_eq_abs, hnorm_t4]
  calc
    |f t - q * ((2 : ℝ) ^ (q - 1) - q) * t ^ 2|
      ≤ max M 0 * |t| ^ 4 / (Nat.factorial 4 : ℝ) := by simpa using hrem
    _ = max M 0 / 24 * |t| ^ 4 := by norm_num; ring

/-- For `q < 0`, the quadratic coefficient `q (2^(q - 1) - q)` in Equation (6.2)
(`ak_complementary_mccarthy_arxiv.tex:596-600`) is strictly negative. -/
theorem scalarNormalization_quadCoeff_neg_of_neg {q : ℝ} (hq : q < 0) :
    q * ((2 : ℝ) ^ (q - 1) - q) < 0 := by
  have hpos : 0 < (2 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos two_pos (q - 1)
  exact mul_neg_of_neg_of_pos hq (by linarith)

/-- At `q = 2`, the quadratic coefficient `q (2^(q - 1) - q)` vanishes. -/
theorem scalarNormalization_quadCoeff_eq_zero_at_two :
    (2 : ℝ) * ((2 : ℝ) ^ ((2 : ℝ) - 1) - 2) = 0 := by
  norm_num

/-- For `q > 2`, the quadratic coefficient `q (2^(q - 1) - q)` is strictly positive. -/
theorem scalarNormalization_quadCoeff_pos_of_gt_two {q : ℝ} (hq : 2 < q) :
    0 < q * ((2 : ℝ) ^ (q - 1) - q) := by
  have hexp_third : Real.exp ((1 : ℝ) / 3) ≤ 3 / 2 := by
    have hneg := Real.add_one_le_exp (-(1 : ℝ) / 3)
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.exp_neg] at hneg
    have hpos : 0 < Real.exp ((1 : ℝ) / 3) := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right hneg hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hexp1 : Real.exp 1 < 4 := by
    have hcube : Real.exp ((1 : ℝ) / 3) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_third 3
    rw [← Real.exp_nat_mul] at hcube
    norm_num at hcube
    linarith
  have hexp_half : Real.exp ((1 : ℝ) / 2) < 2 := by
    have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact hexp1
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 :=
    (Real.lt_log_iff_exp_lt two_pos).mpr hexp_half
  have hmul_log : q / 2 - 1 < (q - 2) * Real.log 2 := by
    have h := mul_lt_mul_of_pos_left hlog2 (by linarith : (0 : ℝ) < q - 2)
    linarith [show (q - 2) * ((1 : ℝ) / 2) = q / 2 - 1 by ring]
  have hexp : 1 + (q - 2) * Real.log 2 ≤ Real.exp ((q - 2) * Real.log 2) := by
    linarith [Real.add_one_le_exp ((q - 2) * Real.log 2)]
  have h2q1 : (2 : ℝ) ^ (q - 1) = 2 * Real.exp ((q - 2) * Real.log 2) := by
    conv_lhs => rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add two_pos, Real.rpow_one]
    rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
  have hgt : q < (2 : ℝ) ^ (q - 1) := by
    rw [h2q1]
    linarith
  exact mul_pos (by linarith) (sub_pos.mpr hgt)

/-- For `q ≥ 2`, the quadratic coefficient `q (2^(q - 1) - q)` in Equation (6.2)
(`ak_complementary_mccarthy_arxiv.tex:596-600`) is nonnegative (with equality at `q = 2`). -/
theorem scalarNormalization_quadCoeff_nonneg_of_two_le {q : ℝ} (hq : 2 ≤ q) :
    0 ≤ q * ((2 : ℝ) ^ (q - 1) - q) := by
  rcases eq_or_lt_of_le hq with rfl | hgt
  · exact scalarNormalization_quadCoeff_eq_zero_at_two.ge
  · exact (scalarNormalization_quadCoeff_pos_of_gt_two hgt).le

end ScalarNormalization

end Papers.arxiv_2608_20937
